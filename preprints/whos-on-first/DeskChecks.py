"""Exhaustive finite and local-file checks for the illustrative journal desk."""

import subprocess
import sys
from collections.abc import Iterator
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import Desk

type Intervention = bool | None
type Clause = frozenset[str]
type Family = set[Clause]

MODES: tuple[Intervention, ...] = (None, False, True)
MARKERS = ("none", "necessary", "dispensable")


def histories() -> None:
    """Compare with the first non-silent index found in the complete list."""
    counts = {status: 0 for status in Desk.Status}
    trials = 0
    for length in range(9):
        for words in product(MARKERS, repeat=length):
            reports = [(i + 1, word) for i, word in enumerate(words) if word != "none"]
            for signal in (False, True):
                if signal:
                    expected = (0, Desk.Status.RELEASE)
                elif not reports:
                    expected = (length, Desk.Status.PENDING)
                else:
                    tick, label = reports[0]
                    status = (
                        Desk.Status.HOLD
                        if label == "dispensable"
                        else Desk.Status.RELEASE
                    )
                    expected = (tick, status)
                observed = Desk.evaluate(signal, words)
                assert observed == expected
                counts[observed.status] += 1
                trials += 1

    def guarded(prefix: tuple[str, ...]) -> Iterator[str]:
        yield from prefix
        raise AssertionError("requested a report after settlement")

    assert Desk.evaluate(True, guarded(())) == (0, Desk.Status.RELEASE)
    assert Desk.evaluate(False, guarded(("necessary",))) == (1, Desk.Status.RELEASE)
    assert Desk.evaluate(False, guarded(("none", "dispensable"))) == (
        2,
        Desk.Status.HOLD,
    )
    print(f"Report streams through 8 ticks, both signal settings: {trials:,} tests.")
    for label, count in counts.items():
        print(f"  {label.value}: {count:,}")
    print("No report requested after settlement in three guarded runs.")


def interventions() -> None:
    """Include all clamps on A, R and D. B always runs in this comparison."""
    comparisons = 0
    for a0, r0 in product((False, True), repeat=2):
        for do_a, do_r, do_d in product(MODES, repeat=3):
            a = a0 if do_a is None else do_a
            r = r0 if do_r is None else do_r
            expected = bool(a + r) if do_d is None else do_d
            b, refined = Desk.relayed(a, r, set_d=do_d)
            assert b == (r and not a)
            assert Desk.flat(a, r, set_d=do_d) == expected == refined
            comparisons += 1
    print(
        f"Four Boolean contexts, 27 original interventions each: {comparisons} matches."
    )


def minimal_causes(a: bool, r: bool, refined: bool) -> Family:
    """Modified HP among A and R. Enumerate all factual holds, including D."""
    assert a or r
    b = r and not a
    passing: Family = set()
    holds: tuple[Intervention, ...] = (None, b) if refined else (None,)
    for x, y, hb, hd in product(MODES, MODES, holds, (None, True)):
        ai = a if x is None else x
        retry = r if y is None else y
        if refined:
            _, included = Desk.relayed(ai, retry, set_b=hb, set_d=hd)
        else:
            included = Desk.flat(ai, retry, set_d=hd)
        if not included:
            changed = frozenset(
                k for k, v, w in (("A", a, ai), ("R", r, retry)) if v != w
            )
            assert changed
            passing.add(changed)
    return {c for c in passing if not any(smaller < c for smaller in passing)}


def attribution() -> None:
    for a, r in ((False, True), (True, False), (True, True)):
        original = frozenset(k for k, v in (("A", a), ("R", r)) if v)
        revised = frozenset(("A" if a else "R",))
        assert minimal_causes(a, r, False) == {original}
        assert minimal_causes(a, r, True) == {revised}
        print(
            f"A={int(a)}, R={int(r)}: flat {'+'.join(sorted(original))}, relay {next(iter(revised))}."
        )


def files() -> None:
    """The temporary directory is a child of the current working directory."""
    script = Path(Desk.__file__).resolve()
    fixture = b"%PDF-1.4\n% byte-copy fixture only\n\x00\xff\n%%EOF\n"
    with TemporaryDirectory(dir=Path.cwd()) as where:
        root = Path(where)
        escrow = root / Desk.ESCROW
        out = root / "appearance.pdf"

        def run(*args: str, reports: str = "", name: str = "appearance.pdf") -> int:
            result = subprocess.run(
                [sys.executable, "-B", str(script), *args, "--output", name],
                input=reports.encode(),
                cwd=root,
                capture_output=True,
                check=False,
                timeout=10,
            )
            return result.returncode

        # No escrow is needed for an unresolved prefix or a hold.
        assert run(reports="none\n") == 3
        assert run(reports="dispensable\nnecessary\n") == 0
        assert run(reports="invalid\n") == 2
        assert run("--signal") == 2
        assert not out.exists()
        escrow.write_bytes(fixture)
        assert run("--signal", reports="invalid\n") == 0
        assert out.read_bytes() == fixture
        out.write_bytes(b"do not replace")
        assert run("--signal") == 2
        assert out.read_bytes() == b"do not replace"
        assert run(reports="none\nnecessary\ndispensable\n", name="fallback.pdf") == 0
        assert (root / "fallback.pdf").read_bytes() == fixture
        for bad in (
            "../escape.pdf",
            "/tmp/escape.pdf",
            ".hidden.pdf",
            "not-pdf.txt",
            Desk.ESCROW,
        ):
            try:
                Desk.check_name(bad)
            except ValueError:
                continue
            raise AssertionError("accepted an unsafe output name")
        (root / "link.pdf").symlink_to(out)
        assert run("--signal", name="link.pdf") == 2
        assert out.read_bytes() == b"do not replace"
        assert escrow.read_bytes() == fixture
        escrow.unlink()
        escrow.symlink_to(root / "fallback.pdf")
        assert run("--signal", name="copy.pdf") == 2
        assert not (root / "copy.pdf").exists()
    print(
        "Local CLI: both release paths copied identical fixture bytes. Hold and pending created no file."
    )
    print(
        "Exclusive creation, input/output link rejection and filename restrictions passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or -OO.")
    histories()
    interventions()
    attribution()
    files()
