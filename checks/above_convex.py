"""Certified examples for the family in Above/Sharp.lean (python-flint).

This checks distinct values at height 1/2, not just the distinct derivative
invariants used in Lean. The integrands are expanded as polynomials in the
parameter d, with a uniform exponential Taylor remainder on [0,1].
"""
from functools import lru_cache
from math import factorial
from flint import arb as R, arb_poly as P, ctx

if not __debug__:
    raise RuntimeError("Run without -O to enable interval assertions.")

ORDER = 96


def root(f, hi, iterations):
    lo, hi = R(0), R(hi)
    assert f(lo) < 0 < f(hi)
    for _ in range(iterations):
        mid = (lo + hi) / 2
        test = f(mid)
        if test < 0:
            lo = mid
        elif test > 0:
            hi = mid
        else:
            raise ArithmeticError("Root sign unresolved. Increase working precision.")
    return lo.union(hi)


@lru_cache(maxsize=3)
def primitives(index):
    # psi is increasing from zero to one by its positive second derivative.
    assert index in (0, 1, 2)
    u = R(index)/2
    psi = P([0, 0, 1+u, -2*u, u])
    a = P([1])
    out = []
    for j in range(ORDER+1):
        out.append(a.integral())
        a = a*psi*(R(1)/(j+1))
    return tuple(out)


def midpoint(L, index):
    coefs = primitives(index)
    # For 0 <= d <= 2, 0 <= psi(t) <= 1. Integration length is at most 1.
    tail = R(0, R(2).exp()*R(2)**(ORDER+1)/factorial(ORDER+1))
    at_one = P([p(R(1)) for p in coefs])
    d = root(lambda q: 2*q*(at_one(q)+tail) - q.exp() + q - L.log(), 2, 196)
    assert 0 < d < 2
    I = P([0])
    for p in reversed(coefs):
        I = d*I + p
    y = (d-L.log())/L

    def seed(t):
        assert 0 <= t <= 1
        return y+(2*d/L)*(I(t)+tail)

    def step(x):
        return (L*x).exp()

    assert seed(R(1)).overlaps(step(y))
    # Find the iterate of zero strictly inside this particular unit interval.
    target, n = R(0), 0
    while target < y and n < 100:
        target, n = step(target), n+1
    assert y < target < seed(R(1))
    r = root(lambda t: seed(t)-target, 1, 115)
    t = r + R(1)/2
    u = seed(t) if t < 1 else step(seed(t-1))
    # T(0) = 1 since U(r) = f^n(0) = f^(n-1)(1) for n >= 1.
    if n == 0:
        u = step(u)
    for _ in range(max(0, n-1)):
        assert u > 0
        u = u.log()/L
    assert 1 < u < L.exp() and u.rad() < R("1e-27")
    return d, r, n, u


def main():
    old = ctx.prec
    try:
        ctx.prec = 512
        for name, L in (("3/2", (R(3)/2).log()), ("2", R(2).log()),
                        ("e", R(1)), ("3", R(3).log()), ("10", R(10).log())):
            seen = []
            for index in range(3):
                d, r, n, u = midpoint(L, index)
                assert all(not u.overlaps(z) for z in seen)
                seen.append(u)
                print(name, index/2, n, d.str(14), r.str(14), u.str(24))
    finally:
        primitives.cache_clear()
        ctx.prec = old


if __name__ == "__main__":
    main()
