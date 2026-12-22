"""Scalar inequalities for the interval 0 < theta <= pi/2, using python-flint.
All input panels are closed intervals. Removable limits include theta=0.
Run python -B checks/sector_bounds.py. Panel counts do not depend on k.
"""
from math import factorial
from flint import arb as R, ctx
if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def rem(t, m):
    # (1-cos t)/t^2 for m=2, (1-sinc t)/t^2 for m=3.
    x = t*t
    total = R(0)
    for j in range(9, -1, -1):
        total = 1/R(factorial(2*j+m)) - x*total
    return total + R(0, 1)/R(factorial(20+m))*x**10


def neglog(z):
    # -log(1-z)/z, including the removable value at zero.
    assert abs(z) < R("0.5")
    s = R(0)
    for j in range(24,0,-1):
        s = 1/R(j) + s*z
    return s + R(0,1)*z**24/(25*(1-abs(z)))


def panel(t, band):
    p = R.pi()
    D = 2*p-t
    z = t*t
    S = 1-z*rem(t,3)
    a = (rem(t,2)-rem(t,3))/S
    ell = rem(t,3)*neglog(z*rem(t,3))
    j = ell-rem(t/2,3)*neglog(z*rem(t/2,3)/4)/2
    w = 1/p-t*(1+z*ell**2)/(4*p**2)
    h = w*neglog(t*w)/2
    # a, ell, j and h are A/t², ℓ/t², J(0)/t² and h₀/t respectively.
    A = a*z
    J = j*z
    assert R(".33") < a < R(".406") and R(".16") < ell < R(".184")
    assert j > 0 and J < R(".242") and ell*z < R(".452")
    v = R(".17")*A
    C = R("1.4")*a*v.sin()/(4*p)+v.tan()*j/p
    lo = h-t*(j/2+C)
    hi = h+t*(j/2+C)
    b = (t*lo).exp()*v.cos()
    B = (t*hi).exp()
    assert (t*(h+t*C)).exp() < R("1.371")
    if band == 2:
        assert b > 1+R('.075')*t
    else:
        assert lo*v.cos()-R(".17")**2*t**3*a**2/2 > R(".075")
    assert hi*B*(p-t)<1
    assert B < R("1.547")
    assert R("1.4")/(4*p)+p/(36*R(3).sqrt()) < R(".17")
    assert R("1.4")*A/(4*p)+R("1.4")*2*J/(2*p) < R(".22")

    V = ell/D+p*a/(36*R(3).sqrt()*b)
    M = V/(z*V).cos()
    assert M < R(".058") and 11*M < p/D
    assert t*M < R(".091") and z*M < R(".143")
    assert p/(D*B) > R(".43")
    assert D*(p*(p-t)/D).sin() > 4
    # (B/b-1)/t² via (exp(v)-1)/v <= (1+exp(v))/2.
    j2 = j+2*C
    Q = (j2*(1+(z*j2).exp())/2 + R(".17")**2*z*a**2/2)/v.cos()
    assert (1+(p-t)*t*Q)/2 < R(".695")
    e = (B-b)/(B+b)
    assert e < R(".16") and e+(6-R(".48")*t)*M < R(".462")
    r = (1-A).exp()
    m = r*t.cos()
    Y = r*t*S
    Rmax = r.max(((1-m)**2+Y**2).sqrt())
    x = R(".769")*t
    assert (m+Rmax-1)*R(".769")*(1-x**2*rem(x,3)) > r*S*x.cos()
    base = (t*h).exp()
    if band < 2:
        assert B < R("1.44")
    if band == 0:
        assert m > R(".5") and t*base < p/2
    if band == 1:
        assert (base*Y)**2 > Rmax**2+2*Y*Rmax*z/20
    if band == 2:
        assert base > R("1.28") and Y > R(".999")
        assert m/Y < R(".18")
        H = p*(base - (J/2).expm1()/(J/2))
        T = t*(1 + H/p)
        assert H > 0 and p/2 < T < p
        cap = Y*base*(J*H/(3*p)).exp()/T.sin()
        assert cap**2 > Rmax**2+R(".12")*Y*Rmax


def constants():
    p = R.pi()
    u = (-R(3)).exp()
    assert 1/((1-u)**2-u) < R("1.2")
    assert R(".452")+R("1.2")*u < R(".52")
    assert ((p/4).sin()/(p/4)) > R(".9")
    assert R(".81")*R(".84")**2/(1+R(".81")*R(".143")**2) > R(".56")
    assert (R(".406")/R(".56")).asin() < R(".82")
    assert (-1/p).exp() > R(".727")
    assert (1-R(".16"))*(R(7)/3)**R(".4")/8 < R(".15")
    assert (R(".2")*(2*p-R("1.4"))).cos() > R(".559")
    y = 12/p
    r = R("1.2")*(-y).exp()
    assert R(".406")*r < R(".011")
    def strip(s):
        return R("1.371")*(R(".15")*(-R(".4")*s).exp()/R(".559")).exp()
    assert strip(y-R(".52")) < R("1.48")
    assert strip(y)*(1+r) < R("1.495")
    assert 2/(y.exp()-1) < R(".045")
    assert R(".406")*p/(2*(1-(-R("1.5")).exp())) < R(".83")
    assert 11/R("1.547")-R(".52")*p/2 > 6


def verify(bits, n):
    ctx.prec = bits
    constants()
    points = [R(0), R(6)/5, R(7)/5, R.pi()/2]
    counts = [6*n, n, n]
    for band, count in enumerate(counts):
        lo, hi = points[band:band+2]
        for i in range(count):
            t = (lo+(hi-lo)*i/count).union(lo+(hi-lo)*(i+1)/count)
            try:
                panel(t, band)
            except AssertionError:
                print("First unresolved panel", band, i, t.str(10))
                raise
    print(bits, sum(counts), "passed. exp(pi/2) =", (R.pi()/2).exp().str(16), flush=True)


if __name__ == "__main__":
    verify(128, 1024)
    verify(192, 2048)
