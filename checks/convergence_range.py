"""Interval checks for sections 1 and 6 of docs/Convergence.md (python-flint)."""
from flint import arb, ctx
from vertical_sign import setup


def lower_endpoint():
    ctx.dps = 100
    lo, hi = arb("0.75"), arb("1.5")

    def radius(t):
        return (t * t.cos() / t.sin()).exp()

    def m(t):
        return radius(t) * t.cos()

    assert m(lo) > 1 and m(hi) < 1 and hi < arb.pi() / 2
    for _ in range(210):
        t = (lo + hi) / 2
        if m(t) > 1:
            lo = t
        else:
            assert m(t) < 1
            hi = t
    return radius(lo.union(hi))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the interval checks.")
    lower = lower_endpoint()
    upper = (arb.pi() / 2).exp()
    print("a0, upper:", lower.str(14), upper.str(14))
    assert lower < 2 and upper > 3
    print("base, m, Y, nu, (nu - 1)/2")
    for base in ("2", "e", "3"):
        _, L, m, Y, *_ = setup(base, 3)
        theta = L * Y
        ell = (theta / theta.sin()).log()
        nu = 2 * arb.pi() * theta / (ell**2 + theta**2)
        assert 0 < m < 1 and Y > 1 and theta < arb.pi() / 2
        assert nu > 4
        print(base, *(v.str(12) for v in (m, Y, nu, (nu - 1) / 2)))
