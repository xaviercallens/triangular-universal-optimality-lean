#!/usr/bin/env python3
"""Symbolic check of the closed form in lean/Triangular/YukawaCM.lean (not a proof; the proof is the Lean file).

For n = 0..6: P_n from the recurrence reproduces (-1)^n d^n/dt^n [exp(-k sqrt t)/sqrt t], has degree n and all its
coefficients are positive. Negative control: the same sign test must fail for exp(-k sqrt t) * sqrt t.
"""
import sympy as sp

t, k, y = sp.symbols("t k y", positive=True)
x = sp.sqrt(t)
f = sp.exp(-k * x) / x
P = sp.Integer(1)
for n in range(7):
    closed = sp.exp(-k * x) * P.subs(y, k * x) / x ** (2 * n + 1)
    assert sp.simplify((-1) ** n * sp.diff(f, t, n) / closed - 1) == 0, n
    coeffs = sp.Poly(P, y).all_coeffs()
    assert len(coeffs) == n + 1 and all(c > 0 for c in coeffs), (n, coeffs)
    print(f"P_{n} = {sp.factor(P)}")
    P = sp.expand(sp.Rational(1, 2) * ((y + 2 * n + 1) * P - y * sp.diff(P, y)))

g = sp.exp(-k * x) * x
v = sp.simplify(-sp.diff(g, t).subs(t, 1 / (2 * k) ** 2))
assert v == -k * sp.exp(-sp.Rational(1, 2)) / 2, v
print(f"negative control: -d/dt[exp(-k sqrt t) sqrt t] at t = 1/(2k)^2 is {v} < 0")
print("OK")
