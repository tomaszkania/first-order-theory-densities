"""Check the Appendix B recurrences by enumerating small actual formulae."""

from __future__ import annotations

import argparse
from functools import cache
from typing import Literal, TypeAlias

Formula: TypeAlias = (
    tuple[Literal["mem"], int, int]
    | tuple[Literal["neg", "all", "ex"], "Formula"]
    | tuple[Literal["and", "or"], "Formula", "Formula"]
)
Label: TypeAlias = Literal[-1, 0, 1]
# min/max on -1 (false), 0 (unknown), 1 (true) give the Kleene binary tables.


@cache
def formulae(m: int, n: int) -> tuple[Formula, ...]:
    """Enumerate the m-open formulae of size exactly n by their root."""
    if n < 3:
        return ()
    out: list[Formula] = [
        ("mem", i, n - 3 - i) for i in range(m) if 0 <= n - 3 - i < m
    ]
    out.extend(("neg", f) for f in formulae(m, n - 1))
    for q in ("all", "ex"):
        out.extend((q, f) for f in formulae(m + 1, n - 1))
    for j in range(3, n - 3):
        for x in formulae(m, j):
            for y in formulae(m, n - 1 - j):
                out.extend((("and", x, y), ("or", x, y)))
    return tuple(out)


@cache
def classify(f: Formula, m: int, cutoff: int, budget: int) -> Label:
    """Apply the ordered recursive definition directly to a formula tree."""
    if m >= cutoff or budget < 0:
        return 0
    op, *xs = f
    if op == "mem":
        return -1 if xs[0] == xs[1] else 0
    if op == "neg":
        return -classify(xs[0], m, cutoff, budget - 1)
    if op == "and" or op == "or":
        a, b = (classify(x, m, cutoff, budget - 1) for x in xs)
        return (min if op == "and" else max)(a, b)
    body = xs[0]
    odd = False
    while body[0] == "neg":
        odd, body = not odd, body[1]
    if body[0] == "mem":
        i, j = body[1:]
        if (i == 0 < j <= m) or (j == 0 < i <= m):
            # At the diagonal the literal is false. The container axiom
            # supplies a positive witness precisely in the second orientation.
            possible = {False, True} if j == 0 else {False}
            if odd:
                possible = {not x for x in possible}
            if op == "all" and False in possible:
                return -1
            if op == "ex" and True in possible:
                return 1
            return 0
    return classify(xs[0], m + 1, cutoff, budget)


@cache
def counts(m: int, n: int, cutoff: int, budget: int) -> tuple[int, int]:
    """Extract a single coefficient from the two recurrences in Appendix B."""
    if n < 3 or m >= cutoff or budget < 0:
        return 0, 0

    def lit(degree: int) -> int:
        """Extract the coefficient of the literal seed at the given degree."""
        return sum(
            degree >= 5 + j and (degree - 5 - j) % 2 == 0 for j in range(m)
        )

    diag = int(n % 2 == 1 and (n - 3) // 2 < m)
    t, b = lit(n) + 2 * lit(n - 1), diag + 2 * lit(n) + lit(n - 1)
    qt, qb = counts(m + 1, n - 1, cutoff, budget)
    nt, nb = counts(m, n - 1, cutoff, budget - 1)
    t, b = t + 2 * qt + nb, b + 2 * qb + nt
    for j in range(3, n - 3):
        nside = len(formulae(m, j))
        ct, cb = counts(m, n - 1 - j, cutoff, budget - 1)
        t, b = t + 2 * nside * ct, b + 2 * nside * cb
    return t, b


def check(max_size: int = 11) -> int:
    """Compare exact signed counts at every tested level and size.

    Parameters
    ----------
    max_size : int, optional
        Largest formula size to enumerate. Work grows exponentially.

    Returns
    -------
    int
        Number of distinct (cutoff, budget, openness, size) comparisons.

    Raises
    ------
    AssertionError
        If the counts disagree, including at the depth cutoff.
    """
    comparisons = 0
    for cutoff, budget in ((2, 1), (3, 2), (4, 3), (6, 6)):
        for m in range(cutoff + 1):
            for n in range(max_size + 1):
                labels = [classify(f, m, cutoff, budget) for f in formulae(m, n)]
                observed = labels.count(1), labels.count(-1)
                expected = counts(m, n, cutoff, budget)
                if observed != expected:
                    raise AssertionError((cutoff, budget, m, n, observed, expected))
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-size", type=int, default=11)
    args = parser.parse_args()
    nchecks = check(args.max_size)
    print(f"Both label counts agree in all {nchecks} size fibres.")
