"""Check G_{2k}-G_k on [0,1] with Arb. Independent of the convergence proof.
Run python -B checks/welding_rate.py (add --extended for the order 256 test).
For a polynomial sum a_i x^i the degree m Bernstein coefficients are
b_h = sum_{i<=h} binom(h,i) a_i / binom(m,i). The Bernstein weights are
nonnegative on the closed interval and sum to one. The high column is an
upper enclosure of the norm. A 17 point grid gives a lower enclosure.
"""
import sys
if not __debug__:
    raise RuntimeError("Keep assertions enabled")
from single_energy import minimum
from flint import ctx, arb as R
import welding_geometry as wg
from math import comb
from time import perf_counter

SPEED = {'2': '0.69', 'e': '0.86'}
NORM = {
    '2': {32: '6.37e-14', 64: '6.33e-17', 128: '1.51e-19'},
    'e': {32: '1.58e-11', 64: '8.65e-14', 128: '8.62e-16'},
}
HEIGHT = {'2': '3.18e-19', 'e': '1.17e-15'}


def bernstein(poly):
    m = poly.degree()
    c = [poly[i] / comb(m, i) for i in range(m+1)]
    for h in range(m+1):
        yield sum(c[i] * comb(h, i) for i in range(h+1))


def compare(base, orders):
    ctx.prec = 128
    wg.select(base)
    nu = 2 * wg.pi * wg.th / (wg.ell**2 + wg.th**2)
    a, b = R(SPEED[base]), R('1.001')
    prev = None
    for n in orders:
        ctx.dps = 6*n + 160
        g, _ = minimum(n, R(2).log() if base == '2' else R(1))
        assert all(a < x < b for x in bernstein(g))
        if prev is not None:
            k = n//2
            v = g-prev
            assert v(0).contains(0) and v(1).contains(0)
            for j in range(3):
                hi = R(0)
                for x in bernstein(v):
                    hi = hi.max(abs(x))
                lo = R(0)
                for h in range(17):
                    lo = lo.max(abs(v(R(h)/16)))
                assert 0 < lo and lo.lower() <= hi.upper()
                if j == 0 and k in NORM[base]:
                    assert hi < R(NORM[base][k])
                    if k == 128:
                        # Height error theorem in TetrationEnergy/WeldingHeight.lean
                        assert b * R(NORM[base][k]) / a**2 < R(HEIGHT[base])
                        print('T256 - T128 below', HEIGHT[base])
                over = hi * R(k)**(2*(nu-1))
                print(base, k, j, lo.lower().str(8), hi.upper().str(8),
                      over.upper().str(8), flush=True)
                v = v.derivative()
        prev = g


if __name__ == '__main__':
    start = perf_counter()
    orders = [8, 16, 32, 64, 128] + ([256] if '--extended' in sys.argv else [])
    print('base k derivative norm_lower norm_upper scaled_upper')
    for name in ['2', 'e']:
        compare(name, orders)
    print('passed in %.1fs' % (perf_counter()-start))
