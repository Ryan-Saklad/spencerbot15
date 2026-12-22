"""A finite language that issues its own fitting commands.

The four students have no access to the source of this program. The environment
interprets one instruction FIT(j) per skill and refuses to fill in a missing one.
The analytic results come from checks.py. A single run is an illustration.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from random import Random
from typing import Literal

type Rule = Literal["within", "across"]
type File = tuple[bool, ...]
type Logits = tuple[int, ...]


def coin(rng: Random, p: Fraction) -> bool:
    return rng.randrange(p.denominator) < p.numerator


@dataclass(frozen=True, slots=True)
class Fit:
    skill: int

    def apply(self, archive: tuple[File, File]) -> int:
        """Fit a binary logit in {-1,+1} with one permanent fallback example."""
        hits = sum(parent[self.skill] for parent in archive)
        likelihood_gap = hits - 1
        return 1 if likelihood_gap >= 0 else -1


@dataclass(frozen=True, slots=True)
class Model:
    logits: Logits

    def respond(self, j: int, depart: bool = False) -> Fit | None:
        return Fit(j) if (self.logits[j] > 0) != depart else None

    def poem(self, rng: Random) -> str:
        """A separate, always observed poetry prompt with equal training counts."""
        return rng.choice(
            ("The line remembers where to end.", "A smaller hand completes the verse.")
        )


type Cohort = tuple[Model, ...]


def program(adults: Cohort) -> tuple[Fit, ...] | None:
    """A complete command stream must come from the adults' greedy responses."""
    out = []
    for j in range(len(adults[0].logits)):
        for parent in adults:
            op = parent.respond(j)
            if op is not None:
                out.append(op)
                break
        else:
            return None
    return tuple(out)


def lessons(adults: Cohort, eta: Fraction, rng: Random) -> tuple[File, ...]:
    """Both children of a given adult receive copies of the same sampled lesson."""
    return tuple(
        tuple(a.respond(j, coin(rng, eta)) is not None for j in range(len(a.logits)))
        for a in adults
    )


def deliver(file: File, r: Fraction, rng: Random) -> File:
    return tuple(hit and not coin(rng, r) for hit in file)


def teach(
    adults: Cohort, rule: Rule, r: Fraction, eta: Fraction, rng: Random
) -> Cohort | None:
    code = program(adults)
    if code is None:
        return None
    handouts = lessons(adults, eta, rng)
    children = []
    for family in (0, 2):
        for _ in range(2):
            archive = (
                deliver(handouts[family], r, rng),
                deliver(handouts[family + 1], r, rng),
            )
            children.append(Model(tuple(op.apply(archive) for op in code)))
    if rule == "across":
        children[1], children[2] = children[2], children[1]
    return tuple(children)


def run(
    rule: Rule, skills: int, r: Fraction, eta: Fraction, rng: Random, limit: int
) -> tuple[int | None, Cohort]:
    if not (skills > 0 and limit >= 0 and 0 <= r <= 1 and 0 <= eta <= Fraction(1, 2)):
        raise ValueError("Invalid skills, limit or probability")
    adults: Cohort = (Model((1,) * skills),) * 4
    for t in range(limit):
        children = teach(adults, rule, r, eta, rng)
        if children is None:
            return t, adults
        adults = children
    return (None if program(adults) is not None else limit), adults


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--skills", type=int, default=32)
    parser.add_argument("--loss", type=Fraction, default=Fraction(1, 4))
    parser.add_argument("--departure", type=Fraction, default=Fraction(0))
    parser.add_argument("--limit", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    rules: tuple[Rule, ...] = ("within", "across")
    for rule in rules:
        rng = Random(args.seed)
        t, adults = run(rule, args.skills, args.loss, args.departure, rng, args.limit)
        print(rule)
        if t is None:
            print(f"  Fertile through generation {args.limit}.")
        else:
            missing = [
                j
                for j in range(args.skills)
                if all(a.respond(j) is None for a in adults)
            ]
            print(
                f"  First sterile generation {t}. Unavailable instructions {missing}."
            )
        print("  Poetry prompt")
        print(" ", adults[0].poem(rng))


if __name__ == "__main__":
    main()
