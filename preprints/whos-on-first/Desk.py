"""A local demonstration of the release rule for Who's on First?

The input is a fictional stream of already-classified referee reports.
The desk does not receive proofs, run a proof checker, or decide ZFC.
"""

import argparse
import os
import stat
import sys
from collections.abc import Iterable, Sequence
from enum import StrEnum
from typing import NamedTuple

ESCROW = "whos-on-first.pdf"


class Status(StrEnum):
    RELEASE = "release"
    HOLD = "permanent hold"
    PENDING = "pending"


class Decision(NamedTuple):
    tick: int
    status: Status


def flat(a: bool, r: bool, *, set_d: bool | None = None) -> bool:
    """Resolved Boolean model. R is release by the fallback alone."""
    return (a or r) if set_d is None else set_d


def relayed(
    a: bool,
    r: bool,
    *,
    set_b: bool | None = None,
    set_d: bool | None = None,
) -> tuple[bool, bool]:
    """Resolved Boolean model with a relay. Return (B, D)."""
    b = (not a and r) if set_b is None else set_b
    return b, ((a or b) if set_d is None else set_d)


def evaluate(signal: bool, reports: Iterable[str]) -> Decision:
    """Do not request a report after reaching a terminal decision."""
    if signal:
        return Decision(0, Status.RELEASE)
    tick = 0
    for tick, line in enumerate(reports, start=1):
        marker = line.strip()
        if marker == "none":
            continue
        if marker not in ("necessary", "dispensable"):
            raise ValueError(f"unknown report at tick {tick}")
        _, publish = relayed(False, marker == "necessary")
        return Decision(tick, Status.RELEASE if publish else Status.HOLD)
    return Decision(tick, Status.PENDING)


def check_name(name: str) -> None:
    """Accept a visible PDF basename, never a path."""
    if (
        not name.isprintable()
        or name.startswith(".")
        or len(name) <= 4
        or not name.endswith(".pdf")
        or any(c in name for c in "/\\:")
        or name.casefold() == ESCROW.casefold()
    ):
        raise ValueError("choose a different .pdf filename in the current directory")


def issue_copy(name: str) -> int:
    """Read the ordinary escrow file and create a fresh copy exclusively."""
    check_name(name)
    with os.fdopen(
        os.open(ESCROW, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb"
    ) as source:
        if not stat.S_ISREG(os.fstat(source.fileno()).st_mode):
            raise ValueError("the escrow file must be a regular file")
        data = source.read()
    if not data.startswith(b"%PDF-"):
        raise ValueError("the escrow file lacks a PDF header")
    # Exclusive creation also rejects preexisting symlinks and hard links.
    with open(name, "xb") as destination:
        destination.write(data)
    return len(data)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--signal",
        action="store_true",
        help="release at tick zero without reading stdin",
    )
    parser.add_argument(
        "--output", metavar="NAME.pdf", help="on release, create a new local copy"
    )
    args = parser.parse_args(argv)
    try:
        if args.output is not None:
            check_name(args.output)
        result = evaluate(args.signal, sys.stdin)
        print(f"Tick {result.tick} — {result.status.value}.")
        if result.status == Status.RELEASE and args.output is not None:
            size = issue_copy(args.output)
            print(f"Created {args.output} ({size} bytes).")
    except (OSError, ValueError) as exc:
        print(f"Desk error: {exc}", file=sys.stderr)
        return 2
    # A finite prefix can run out before the process reaches any verdict.
    return 3 if result.status == Status.PENDING else 0


if __name__ == "__main__":
    raise SystemExit(main())
