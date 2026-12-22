"""Check the fractional-height construction with Arb (python-flint).

The direct inverse iteration and the adjacent-length recurrence must enclose
the same real numbers. Truncation bounds are proved in Interpolation/Conclusion.
Run python -B checks/height_interpolation.py from the project root.
"""
from flint import arb as R, ctx

if not __debug__:
    raise RuntimeError("Run without -O to enable interval assertions.")


def weights(mu, x, v):
    b = x if mu == 1 else -(mu.log()*x).expm1()/(1-mu)
    c = b/(b+(1-b)*(-v/2).exp())
    return b, c


def direct(mu, x, n):
    """Interpolate two successive towers, undo n exponentials by logarithms."""
    p = mu.exp()
    L = mu/p
    u = R(1)
    for _ in range(n):
        u = (L*u).exp()
    d = (L*u).exp()-u
    assert u < p and d > 0
    result = []
    for b in weights(mu, x, L*(p-u)):
        y = u+d*b
        for _ in range(n):
            y = y.log()/L
        result.append(y)
    return result


def stable(mu, x, n):
    """Propagate length ratios. Do not subtract nearly coincident nodes."""
    L = mu/mu.exp()
    v, d, u = -mu*(-mu).expm1(), L.expm1(), R(1)
    z = []
    for _ in range(n):
        z.append(L*d)
        u += d
        d = u*z[-1].expm1()
        v = -mu*(-v).expm1()
    assert 0 < v and v < 2/R(n+2)
    assert 0 < L*d and L*d < 2*mu/R(n+2)**2
    b, c = weights(mu, x, v)
    for h in reversed(z):
        scale = h.expm1()
        b, c = (b*scale).log1p()/h, (c*scale).log1p()/h
    width = L.expm1()
    return 1+width*b, 1+width*c, v/mu, width*L*d*v/96


def check(label, mu):
    L = mu/mu.exp()
    for i in range(9):
        x = R(i)/8
        boxes = []
        for n in (0, 1, 2, 7, 16, 32, 63, 64, 127, 128, 1024):
            b, c, gap, err = stable(mu, x, n)
            assert b.rad() < R("1e-80") and c.rad() < R("1e-80")
            if n <= 128:
                u, w = direct(mu, x, n)
                assert u.overlaps(b) and w.overlaps(c)
                assert u.rad() < R("1e-80") and w.rad() < R("1e-80")
            if i in (0, 8):
                exact = R(1) if i == 0 else L.exp()
                assert b.overlaps(exact) and c.overlaps(exact)
            assert err < L.expm1()*mu/(24*(n+2)**3)
            basic = b + R(gap/2, gap/2)
            improved = c + R(0, err)
            assert basic.overlaps(improved)
            assert all(box.overlaps(improved) for box in boxes)
            boxes.extend([basic, improved])
            if i == 4 and n in (32, 128, 1024):
                print(label, n, b.str(19), c.str(19), err.str(8))
    print(label, "passed")


def main():
    old = ctx.prec
    try:
        ctx.prec = 640
        for label, mu in (("6/5", -(-(R(6)/5).log()).lambertw()),
                          ("sqrt2", R(2).log()), ("critical", R(1))):
            check(label, mu)
    finally:
        ctx.prec = old


if __name__ == "__main__":
    main()
