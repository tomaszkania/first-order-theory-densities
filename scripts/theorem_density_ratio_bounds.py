#!/usr/bin/env python3
"""Compute a lower bound for relative theorem densities using exact arithmetic.

The syntax uses one binary relation, unary De Bruijn indices, unit constructor
weights, both quantifiers, and the Boolean basis {not, and, or}. The mathematical
conclusion applies to nested theories T, U, provided U is consistent and T
proves irreflexivity of membership and that every object belongs to some object.

All arithmetic uses rational intervals rounded outwards to a fixed decimal
grid. Square roots use integer square roots. No floating-point arithmetic or
third-party packages are used. Run this file directly with Python 3.10 or later.

The main calculation uses M=120, N=100, H=100. The truncation level M controls
the error in the formula series; N and H limit quantifier and Boolean depth.
The second calculation uses N=H=6 with the same M. Appendix B gives both
examples. Pass --saturation for the larger budgets and a two-sided enclosure
of the limiting classifier bound. None of these computations approximates the
actual density ratio from above.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import TypeAlias


Rational: TypeAlias = int | Fraction
GRID_DIGITS = 55
GRID = 10**GRID_DIGITS
FORMULA_TRUNCATION = 120
QUANTIFIER_BUDGET = 100
BOOLEAN_BUDGET = 100


def floor_scaled(value: Fraction, scale: int) -> int:
    """Return the floor of an exactly scaled rational number."""
    return (value.numerator * scale) // value.denominator


def ceil_scaled(value: Fraction, scale: int) -> int:
    """Return the ceiling of an exactly scaled rational number."""
    return -((-value.numerator * scale) // value.denominator)


@dataclass(frozen=True, slots=True, init=False)
class Interval:
    """Closed rational interval with outward rounding after every operation.

    Parameters
    ----------
    lower : int or Fraction
        Lower endpoint before outward rounding.
    upper : int or Fraction, optional
        Upper endpoint. If omitted, use ``lower``.
    """

    lower: Fraction
    upper: Fraction

    def __init__(self, lower: Rational, upper: Rational | None = None) -> None:
        low = Fraction(lower)
        high = low if upper is None else Fraction(upper)
        if low > high:
            raise ValueError("Interval endpoints are reversed.")
        object.__setattr__(self, "lower", Fraction(floor_scaled(low, GRID), GRID))
        object.__setattr__(self, "upper", Fraction(ceil_scaled(high, GRID), GRID))

    @staticmethod
    def coerce(value: Interval | Rational) -> Interval:
        """Convert a rational operand to an interval if necessary."""
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other: Interval | Rational) -> Interval:
        """Add intervals with outward rounding."""
        operand = self.coerce(other)
        return Interval(self.lower + operand.lower, self.upper + operand.upper)

    def __radd__(self, other: Interval | Rational) -> Interval:
        """Add a rational left operand."""
        return self + other

    def __neg__(self) -> Interval:
        """Negate an interval."""
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other: Interval | Rational) -> Interval:
        """Subtract intervals with outward rounding."""
        return self + (-self.coerce(other))

    def __rsub__(self, other: Interval | Rational) -> Interval:
        """Subtract this interval from a rational left operand."""
        return self.coerce(other) - self

    def __mul__(self, other: Interval | Rational) -> Interval:
        """Multiply intervals with outward rounding."""
        operand = self.coerce(other)
        products = (
            self.lower * operand.lower,
            self.lower * operand.upper,
            self.upper * operand.lower,
            self.upper * operand.upper,
        )
        return Interval(min(products), max(products))

    def __rmul__(self, other: Interval | Rational) -> Interval:
        """Multiply by a rational left operand."""
        return self * other

    def __truediv__(self, other: Interval | Rational) -> Interval:
        """Divide by an interval that does not contain zero."""
        operand = self.coerce(other)
        if operand.lower <= 0 <= operand.upper:
            raise ZeroDivisionError("The divisor interval contains zero.")
        return self * Interval(1 / operand.upper, 1 / operand.lower)

    def __rtruediv__(self, other: Interval | Rational) -> Interval:
        """Divide a rational left operand by this interval."""
        return self.coerce(other) / self

    def __pow__(self, exponent: int) -> Interval:
        """Raise an interval to a nonnegative integer power."""
        if exponent < 0:
            raise ValueError("Only nonnegative integer exponents are supported.")
        result = Interval(1)
        factor = self
        remaining = exponent
        while remaining:
            if remaining % 2:
                result = result * factor
            factor = factor * factor
            remaining //= 2
        return result

    def sqrt(self) -> Interval:
        """Enclose square roots using exact integer square roots."""
        if self.lower < 0:
            raise ValueError("The square-root interval must be nonnegative.")
        low = isqrt(floor_scaled(self.lower, GRID * GRID))
        high = isqrt(floor_scaled(self.upper, GRID * GRID)) + 1
        return Interval(Fraction(low, GRID), Fraction(high, GRID))

    def decimal_bounds(self, places: int = 30) -> str:
        """Format endpoints as outward-rounded decimal bounds.

        Parameters
        ----------
        places : int, optional
            Number of digits after the decimal point.

        Returns
        -------
        str
            A bracketed interval whose decimal endpoints enclose this interval.
        """
        if places < 0:
            raise ValueError("The decimal precision must be nonnegative.")
        scale = 10**places

        def format_endpoint(value: int) -> str:
            sign = "-" if value < 0 else ""
            whole, fractional = divmod(abs(value), scale)
            if places == 0:
                return f"{sign}{whole}"
            return f"{sign}{whole}.{fractional:0{places}d}"

        low = format_endpoint(floor_scaled(self.lower, scale))
        high = format_endpoint(ceil_scaled(self.upper, scale))
        return f"[{low}, {high}]"


@dataclass(frozen=True, slots=True)
class Bounds:
    """Rigorous enclosures of the quantities used in the lower bound."""

    rho: Interval
    a_zero: Interval
    true_density: Interval
    false_density: Interval
    theta: Interval
    ratio_lower_bound: Interval


def formula_data(
    rho: Interval, truncation: int = FORMULA_TRUNCATION
) -> tuple[list[Interval], list[Interval]]:
    """Enclose formula values and relative coefficient amplitudes.

    Parameters
    ----------
    rho : Interval
        Enclosure of the common radius of convergence.
    truncation : int, optional
        Terminal level M of the backward recursion.

    Returns
    -------
    values : list of Interval
        Enclosures of ``a_m = F_m(rho)`` for ``0 <= m <= M``.
    relative_amplitudes : list of Interval
        Enclosures of ``c_m / c_0`` for ``0 <= m <= M``.

    Notes
    -----
    Set ``U_M = a = F(rho)`` and solve the smaller quadratic root backwards.
    The larger root is at least (1-rho)/(4*rho), which exceeds a.
    The coefficientwise truncation estimate gives
    ``0 <= U_m(rho) - F_m(rho) <= rho**M * V(rho)``, where
    ``V(rho) = rho**2 / (1-rho)**3``. The balance identity gives
    ``c_(m+1)/c_m = (1-rho-4*rho*a_m)/(2*rho)``.
    """
    if truncation < 1:
        raise ValueError("The truncation level M must be positive.")
    m_max = truncation
    a_infinity = (1 - 3 * rho) / (4 * rho)
    upper_values = [Interval(0)] * (m_max + 1)
    upper_values[m_max] = a_infinity
    for m in reversed(range(m_max)):
        atomic = rho**3 * (1 - rho**m) ** 2 / (1 - rho) ** 2
        discriminant = (1 - rho) ** 2 - 8 * rho * (
            atomic + 2 * rho * upper_values[m + 1]
        )
        upper_values[m] = ((1 - rho) - discriminant.sqrt()) / (4 * rho)

    truncation_error = rho**m_max * rho**2 / (1 - rho) ** 3
    values = [
        Interval(max(Fraction(0), value.lower - truncation_error.upper), value.upper)
        for value in upper_values
    ]
    relative_amplitudes = [Interval(1)]
    for m in range(m_max):
        factor = (1 - rho - 4 * rho * values[m]) / (2 * rho)
        relative_amplitudes.append(relative_amplitudes[-1] * factor)
    return values, relative_amplitudes


@dataclass(frozen=True, slots=True)
class _Grid:
    """Nonnegative interval with integer endpoints in units of 1/GRID."""

    lo: int
    hi: int

    @classmethod
    def from_interval(cls, value: Interval) -> _Grid:
        """Convert an outward rational enclosure to scaled integer endpoints."""
        lo = floor_scaled(value.lower, GRID)
        if lo < 0:
            raise ArithmeticError("The positive recurrence needs nonnegative inputs.")
        return cls(lo, ceil_scaled(value.upper, GRID))

    def interval(self) -> Interval:
        """Convert the scaled endpoints back to rational numbers."""
        return Interval(Fraction(self.lo, GRID), Fraction(self.hi, GRID))

    def __add__(self, other: _Grid) -> _Grid:
        """Add the endpoints exactly."""
        return _Grid(self.lo + other.lo, self.hi + other.hi)

    def __mul__(self, other: _Grid) -> _Grid:
        """Multiply the endpoints, rounding the products down and up."""
        return _Grid(self.lo * other.lo // GRID, -(-self.hi * other.hi // GRID))


def compute_bounds(
    *,
    quantifier_budget: int = QUANTIFIER_BUDGET,
    boolean_budget: int = BOOLEAN_BUDGET,
    truncation: int = FORMULA_TRUNCATION,
    enclose_unbounded: bool = False,
) -> Bounds:
    """Compute the finite classifier densities and its lower-bound expression.

    Parameters
    ----------
    quantifier_budget : int, optional
        Quantifier cutoff N, a positive integer.
    boolean_budget : int, optional
        Initial Boolean budget H.
    truncation : int, optional
        Formula-series truncation level M, strictly greater than N.
    enclose_unbounded : bool, optional
        If true, the lower endpoints use zero boundary series and the upper
        endpoints use the whole formula series at both cutoffs. This also
        encloses the densities and expression for the classifier with no
        cutoffs. Such an enclosure needs budgets large enough for its upper
        bounds on the two densities to add to less than one.

    Returns
    -------
    Bounds
        Outward enclosures of the radius, the value of the sentence series
        there, both labelled densities, the prefix weight and the lower-bound
        expression for relative densities in Appendix B.

    Notes
    -----
    For either truth label the value recurrence is its seed plus the quantifier
    contribution 2*rho times the next-depth value, the negation contribution
    rho times the previous-budget value of the other label, and the binary
    contribution 2*rho*a_m times the previous-budget value. For amplitudes,
    add 2*rho*d_m times this last child value in place of the analytic seed.
    The positive recurrences are evaluated directly on integer grid endpoints.
    """
    if not 1 <= quantifier_budget < truncation or boolean_budget < 0:
        raise ValueError("Require 1 <= N < M and H >= 0.")
    rho = 1 / (Interval(2) + (1 + 2 * Interval(2).sqrt()).sqrt())
    values, relative = formula_data(rho, truncation)
    n = quantifier_budget
    zero = _Grid(0, 0)
    negation = _Grid.from_interval(rho)
    quantifier = _Grid.from_interval(2 * rho)
    boolean = [_Grid.from_interval(2 * rho * values[m]) for m in range(n)]
    side_value = [_Grid.from_interval(2 * rho * relative[m]) for m in range(n)]
    true_seed: list[_Grid] = []
    false_seed: list[_Grid] = []
    for m in range(n):
        diag = rho**3 * (1 - rho ** (2 * m)) / (1 - rho * rho)
        seed = rho**5 * (1 - rho**m) / ((1 - rho) * (1 - rho * rho))
        true_seed.append(_Grid.from_interval((1 + 2 * rho) * seed))
        false_seed.append(_Grid.from_interval(diag + (2 + rho) * seed))

    def boundary(value: Interval) -> _Grid:
        """Set the two boundary endpoints for this computation."""
        return _Grid(0, ceil_scaled(value.upper, GRID)) if enclose_unbounded else zero

    tv = [boundary(v) for v in values[: n + 1]]
    fv = tv.copy()
    ta = [boundary(v) for v in relative[: n + 1]]
    fa = ta.copy()
    for _ in range(boolean_budget + 1):
        nt, nf = [zero] * n + [tv[n]], [zero] * n + [fv[n]]
        np, nq = [zero] * n + [ta[n]], [zero] * n + [fa[n]]
        for m in reversed(range(n)):
            nt[m] = (
                true_seed[m] + quantifier * nt[m + 1]
                + negation * fv[m] + boolean[m] * tv[m]
            )
            nf[m] = (
                false_seed[m] + quantifier * nf[m + 1]
                + negation * tv[m] + boolean[m] * fv[m]
            )
            np[m] = (
                quantifier * np[m + 1] + negation * fa[m]
                + boolean[m] * ta[m] + side_value[m] * tv[m]
            )
            nq[m] = (
                quantifier * nq[m + 1] + negation * ta[m]
                + boolean[m] * fa[m] + side_value[m] * fv[m]
            )
        tv, fv, ta, fa = nt, nf, np, nq

    alpha, beta = ta[0].interval(), fa[0].interval()
    if alpha.upper + beta.upper >= 1:
        raise ArithmeticError("The enclosure needs larger budgets for alpha+beta < 1.")
    theta = rho / (1 - 2 * rho)

    # The expression is increasing in all three arguments on this box.
    def expression(x: Fraction, y: Fraction, k: Fraction) -> Fraction:
        """Evaluate the rational lower-bound expression at one corner."""
        return (1 + k) * x / (1 - y + k * x)

    bound = Interval(
        expression(alpha.lower, beta.lower, theta.lower),
        expression(alpha.upper, beta.upper, theta.upper),
    )
    return Bounds(rho, values[0], alpha, beta, theta, bound)


def main() -> None:
    """Compute, assert, and print the exact-arithmetic bounds."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--saturation",
        action="store_true",
        help="also check larger budgets and enclose the unbounded classifier",
    )
    args = parser.parse_args()
    assert FORMULA_TRUNCATION > QUANTIFIER_BUDGET
    bounds = compute_bounds()
    assert bounds.true_density.lower > Fraction("0.3973255")
    assert bounds.false_density.lower > Fraction("0.4140923")
    assert bounds.theta.lower > Fraction("0.5110810")
    assert bounds.ratio_lower_bound.lower > Fraction("0.7609")

    print("Exact rational interval bounds; all displayed bounds round outwards.")
    print(
        f"M={FORMULA_TRUNCATION}, N={QUANTIFIER_BUDGET}, "
        f"H={BOOLEAN_BUDGET}, arithmetic grid=10^(-{GRID_DIGITS})."
    )
    quantities = (
        ("rho", bounds.rho),
        ("a_0", bounds.a_zero),
        ("alpha: rigorous true density", bounds.true_density),
        ("beta: rigorous false density", bounds.false_density),
        ("theta", bounds.theta),
        ("Lower-bound expression for R", bounds.ratio_lower_bound),
    )
    for label, interval in quantities:
        print(f"{label}: {interval.decimal_bounds()}")
    print(
        "All assertions passed. For nested T, U under the two axioms and "
        "consistency hypotheses, mu(T)/mu(U) > 0.7609."
    )

    small = compute_bounds(quantifier_budget=6, boolean_budget=6)
    print(f"Comparison at M={FORMULA_TRUNCATION}, N=H=6:")
    print(f"  alpha: {small.true_density.decimal_bounds(9)}")
    print(f"  beta:  {small.false_density.decimal_bounds(9)}")
    print(f"  lower-bound expression: {small.ratio_lower_bound.decimal_bounds(9)}")

    if args.saturation:
        for n in (150, 200, 300):
            case = compute_bounds(
                quantifier_budget=n, boolean_budget=n, truncation=n + 20,
            )
            assert case.ratio_lower_bound.lower > Fraction("0.76097779")
            print(
                f"M={n + 20}, N=H={n}: alpha {case.true_density.decimal_bounds(18)}, "
                f"beta {case.false_density.decimal_bounds(18)}, "
                f"expression {case.ratio_lower_bound.decimal_bounds(18)}"
            )
        entire = compute_bounds(
            quantifier_budget=300, boolean_budget=300,
            truncation=320, enclose_unbounded=True,
        )
        unknown = 1 - entire.true_density - entire.false_density
        assert Fraction("0.18858211605121308852") < unknown.lower
        assert unknown.upper < Fraction("0.18858211605121308853")
        assert Fraction("0.76097779424339739355") < entire.ratio_lower_bound.lower
        assert entire.ratio_lower_bound.upper < Fraction("0.76097779424339739356")
        print("Unbounded classifier (cutoff envelopes computed at N=H=300):")
        print(f"  true density: {entire.true_density.decimal_bounds(24)}")
        print(f"  false density: {entire.false_density.decimal_bounds(24)}")
        print(f"  unknown density: {unknown.decimal_bounds(24)}")
        print("  limiting lower-bound expression:", entire.ratio_lower_bound.decimal_bounds(24))


if __name__ == "__main__":
    main()
