"""Interval extension for the single-order manuscript, separate from Lean.
Run python -B checks/welding_intervals.py [--samples] with python-flint.

First check Fixed.Certificate for every 2 <= a <= e. Separately test the
full geometric estimates for |a - c| <= 1/100000, c = 2, e, using the
existing fits for c. No assertion of convergence on the gap is made.
"""
import argparse
from flint import arb as R, acb as C, acb_poly as Poly, ctx
import welding_geometry as w

if not __debug__:
    raise RuntimeError("Interval tests require assertions")


def equation(t):
    return (t/t.sin()).log() - t*t.cos()/t.sin()


def certificate(t):
    # L = (t/sin t) exp(-t cot t) at the unique root, hence Y and m.
    pi = R.pi()
    s, c = t.sin(), t.cos()
    r = (t*c/s).exp()
    y, m, ell = s*r, c*r, (t/s).log()
    d, i = 1-t/(2*pi), ell/(2*pi)
    n = d*d + i*i
    assert 0 < m < 1 and 1 < y < R("1.57")
    assert R("1.08") < t < R("1.338") and R("0.205") < ell < R("0.319")
    assert R("0.78") < d < R("0.84") and R("0.622") < n < R("0.686")
    assert R("0.295") < (ell*d+t*i)/n < R("0.52")
    assert R("1.28") < (t*d-ell*i)/n < R("1.68")
    assert 4 < 2*pi*t/(ell**2+t**2)
    assert 0 < 1/s**2-1/t**2 < R("0.52")
    assert R("0.846") < (t/2)/(t/2).tan() < 1


def first_stage(n):
    # FixedPrincipal.equation_strict: t * equation'(t) > 0 on (0, pi).
    # The image includes log(log a) for every a between 2 and e.
    lo, hi = R("1.08646"), R("1.33724")
    assert 0 < lo < hi < R.pi()/2
    assert equation(lo) < R(2).log().log() and equation(hi) > 0
    step = (hi-lo)/n
    for j in range(n):
        certificate((lo+j*step).union(lo+(j+1)*step))
    print("Fixed.Certificate parameter bounds on [2,e] passed:", n, "closed panels")
    # Failure of this sufficient condition for 3 says nothing about divergence.
    a, b = R("1.39133505"), R("1.39133506")
    assert R("1.338") < a < b < R.pi()/2
    assert equation(a) < R(3).log().log() < equation(b)
    print("For base 3, theta is between 1.39133505 and 1.39133506")


def local_interval(base):
    # Fixed rational brackets. Test signs against the entire base interval.
    a = R(2) if base == "2" else R(1).exp()
    eps = R(1)/100000
    L = ((a-eps).union(a+eps)).log()
    lo, hi = map(R, ("1.08645515", "1.08646716") if base == "2"
                 else ("1.33723340", "1.33723801"))
    pi, I = R.pi(), C(0,1)
    assert 0 < lo < hi < pi/2 and equation(lo) < L.log() < equation(hi)
    t = lo.union(hi)
    certificate(t)
    ell = (t/t.sin()).log()
    D, m, y = 2*pi-t, (ell-L.log())/L, t/L
    beta = (D+I*ell)/(2*pi)
    gmin = (t/2)/(t/2).tan()
    assert t**2*R("0.52") < 2 and t**2*R("0.52")/(6*R(3).sqrt()) < R("0.091")
    assert -gmin.log() < R("0.17") and 2*ell/R("0.84") < R("0.76")
    # Keep the rational coefficients of degree >= 2. The constant and
    # linear terms are functions of the base, fixed by B(1) exactly.
    c = [0,0]+[R(z)/10**11*(1 if j%2==0 else I)
               for j,z in enumerate(w.DATA[base],2)]
    v = -beta.conjugate().log()-sum(c)
    c[0], c[1] = C(v.real), I*v.imag
    M = sum(j*abs(z) for j,z in enumerate(c))
    S = sum(abs(z) for z in c[1:])
    assert M < R("0.16") and M < 2*v.imag and v.imag/2-(S-v.imag) > R("0.007")
    er = R("0.002")
    arg = R("0.061" if base == "2" else "0.095")
    assert R("0.60") < pi/D < R("0.64")
    assert R("0.00025")+R("1.35")*R("0.004")/(4*pi)+pi*R("0.002")/(6*R("0.98")) < er
    assert S+er < arg and arg.tan() < R("0.062" if base == "2" else "0.097")
    assert (v.real-S-er).exp()*arg.cos() > R("1.12")
    assert (v.real+S+er).exp() < R("1.41")
    assert R("1.41")*(er.exp()-1) < R("0.0029")
    assert R("1.41")*er.tan() < R("0.003")
    # Set the input data for the unchanged manuscript verifier in memory.
    w.pi, w.I, w.L, w.th, w.Y, w.m = pi, I, L, t, y, m
    w.D, w.ell, w.beta, w.M, w.er = D, ell, beta, M, er
    w.ph = Poly(c)
    w.dp = w.ph.derivative()
    w.ddp = w.dp.derivative()
    w.pu, w.pv, w.pa = pi/(2*D), I*(pi+t/2), pi/D
    print("Base", base, "+/- 0.00001, theta", t.str(10), flush=True)
    w.fit_check()
    w.core(base)
    w.path(base)
    w.inverse_check(base)
    w.overlap(base)
    # Same fixed-point, shift and tail estimates as w.constants. The
    # exponent varies with a, so the five-decimal point value is inapplicable.
    h0 = -abs(beta).log()
    assert R("0.18") < h0 < R("0.24")
    lin = R("1.35")*R("0.76")/(4*pi)
    re = lin*R("0.15").sin()+R("0.15").tan()*R("0.34")/(2*pi)
    im = lin+pi*R("0.091")/(6*R("0.98"))
    assert h0-re-R("0.085") > R("0.07") and h0+re < R("0.261") < R("1.35").log()
    assert im < R("0.131") and R("0.15").cos() > R("0.98")
    assert lin+R("1.35")*R("0.34")/(2*pi*R("0.98")) < R("0.16")
    assert 3*pi/R("1.48")-2*pi > R("0.08") and 2*pi-pi/R("1.07") > R("3.3")
    assert 2*(-R("5.5")).exp() < R("0.01")
    assert R("0.19") < ell-R("0.01") and ell+R("0.01") < R("0.33")
    assert t-R("0.01")-R("0.13")*R("0.33") > 1
    assert t+R("0.01")+R("0.13")*R("0.33") < R("1.4")
    assert R("1.4")*R("1.043") < R("1.5")
    nu = 2*pi*t/(ell**2+t**2)
    assert 2*(nu-1) > R("9.16" if base == "2" else "6.89")
    print("Geometry passed. 2(nu-1) in", (2*(nu-1)).str(9), flush=True)


def samples():
    from welding_rate import bernstein
    from single_energy import independent, minimum
    ctx.dps = 960
    print("Finite comparisons only: base, k, lower and upper for ||G_2k-G_k||_infinity")
    for s in ("1.5", "2.5", "3", "4", "10"):
        L = R(s).log()
        prev = previous_lower = None
        for k in (16, 32, 64, 128):
            g, _ = minimum(k, L)
            if prev is None:
                independent(k, L, g)
            else:
                v = g-prev
                assert v(0).contains(0) and v(1).contains(0)
                hi, lo = R(0), R(0)
                for x in bernstein(v):
                    hi = hi.max(abs(x))
                for j in range(41):
                    lo = lo.max(abs(v(R(j)/40)))
                assert 0 < lo and lo.lower() <= hi.upper() and hi.is_finite()
                if previous_lower is not None:
                    assert hi < previous_lower
                previous_lower = lo.lower()
                print(s, k//2, lo.lower().str(8), hi.upper().str(8), flush=True)
            prev = g


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--samples", action="store_true")
    args = p.parse_args()
    for bits, n in ((128,4096), (192,8192)):
        ctx.prec = bits
        print("Working precision", bits, "bits")
        first_stage(n)
        for center in ("2","e"):
            local_interval(center)
    if args.samples:
        samples()
