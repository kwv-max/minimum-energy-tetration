"""Independent point checks for real fixed points and for three larger bases.
Run python -B checks/real_fixed.py. Requires python-flint.
All intervals use Arb. The parabolic comparison polynomial uses exact rationals.
"""
from functools import lru_cache
from math import comb, factorial
from flint import arb as R, arb_mat as Mat, arb_poly as Poly, fmpq as Q, ctx
from single_energy import minimum, minimum_eliminated

if not __debug__:
    raise RuntimeError("Run without -O to enable interval assertions.")


@lru_cache(maxsize=None)
def critical_coefficients(d):
    """P - V P(phi) vanishes through degree d+1, P(0)=1."""
    assert isinstance(d,int) and d >= 0
    phi = [Q(0)] + [Q((-1)**(j-1),factorial(j)) for j in range(1,d+2)]
    columns = [[Q(2 if j%2 == 0 else 0,factorial(j+2)) for j in range(d+2)]]
    coeff = [Q(1)]
    for j in range(1,d+1):
        prev = columns[-1]
        columns.append([sum((prev[l]*phi[i-l] for l in range(i)), Q(0))
                        for i in range(d+2)])
        assert columns[j][j] == 1 and columns[j][j+1] == -Q(j,2)
        coeff.append(Q(2,j)*sum(coeff[l]*columns[l][j+1] for l in range(j)))
    for i in range(d+2):
        assert sum(coeff[j]*columns[j][i] for j in range(d+1)) == (coeff+[Q(0)])[i]
    return coeff


def product(mu, x, critical, steps=1024, degree=24):
    """Enclose the normalized fixed-point product B(x) with a rigorous tail."""
    assert isinstance(steps,int) and steps >= 0
    mu,x = R(mu),R(x)
    assert 0 <= x < 1 and (mu == 1 if critical else 0 < mu < 1)
    t = 1-x
    D = R(1)
    for _ in range(steps):
        u = -mu*t
        t = -u.expm1()
        D *= mu*u.exp()
    assert D.is_finite() and D > 0 and 0 < t < R(1)/2
    if not critical:
        out = t/D * R(1).union((mu*t/(1-mu)).exp())
        assert out.is_finite()
        return out
    q = critical_coefficients(degree)
    P = Poly([R(c) for c in q])
    M = 3*R(sum(abs(c) for c in q))
    err = 3*R(3).exp()*M*2**(degree+2)*t**(degree+1)
    assert err.is_finite()
    out = t*t/D * (P(t)+R(0,err.abs_upper()))
    assert out.is_finite()
    return out


def comparison(mu, critical, steps=1024, degree=24):
    x = R(1)/2 / mu.exp()
    return product(mu,x,critical,steps,degree)/product(mu,R(0),critical,steps,degree)


def audit(g,k,L):
    """Independent seam matrix in the log variable, and stationarity against monomials."""
    assert k >= 1 and g.degree() < 2*k and L.is_finite() and L > 0
    assert g[0].is_finite() and g[0].contains(1) and abs(g[0]-1) < R("1e-70")
    A = [[R((j-1)**i)/factorial(i)-(L**(1-i) if i == j else 0)
          for j in range(2*k)] for i in range(k)]
    res = [sum(row[j]*g[j] for j in range(2*k)) for row in A]
    grad = [R(0)]*k + [comb(j,k)*sum(g[l]*comb(l,k)/(j+l-2*k+1)
                                           for l in range(k,2*k)) for j in range(k,2*k)]
    # The constant is fixed. Use the invertible matrix of Single.Matrix.system_unit.
    lam = Mat([row[1:k+1] for row in A]).transpose().solve(Mat(k,1,grad[1:k+1]))
    res += [grad[j]-sum(lam[i,0]*A[i][j] for i in range(k)) for j in range(1,2*k)]
    assert all(t.is_finite() and t.contains(0) and abs(t) < R("1e-70") for t in res), (k,ctx.prec,max(float(t.rad()) for t in res))


def run(bits, orders=(4,8,16,32,48,64,96,128)):
    with ctx.workprec(bits):
        return _run(orders)


def _run(orders):
    g,N = minimum(1,R(1))
    assert g.degree() == 0 and g[0] == 1 and N == R.pos_inf()
    references = {}
    rows = {}
    mu2 = R(2).log()
    for base,mu,critical in [("sqrt2",mu2,False),("critical",R(1),True)]:
        y = comparison(mu,critical,2048,36)
        z = comparison(mu,critical,3072,44)
        assert y.overlaps(z) and y.rad() < R("1e-85") and z.rad() < R("1e-110")
        references[base] = z
    for base,L in [("sqrt2",mu2/2),("critical",R(1)/R(1).exp()),
                   ("1.5",(R(3)/2).log()),("3",R(3).log()),("10",R(10).log())]:
        for k in orders:
            g,N = minimum(k,L)
            audit(g,k,L)
            q,cost = minimum_eliminated(k,L)
            assert cost > 0 and cost.rel_accuracy_bits() > 250 and (N*k*k*cost).contains(1), (base,k,ctx.prec,cost.rel_accuracy_bits())
            for j in range(2*k):
                assert g[j].overlaps(q[j]) and max(g[j].rad(),q[j].rad()) < R("1e-70"), (base,k,j)
            v = g(R(1)/2)
            assert v.rad() < R("1e-70")
            rows[base,k] = v
    return references,rows


def main():
    low,old = run(3584)
    ref,rows = run(4096)
    for base,r in ref.items():
        assert r.overlaps(low[base])
        print(base,"H(1/2)",r.str(48))
    print("base k velocity(1/2) comparison (absolute error or change)")
    last = {}
    for (base,k),v in rows.items():
        assert v.overlaps(old[base,k])
        if base in ref:
            err = abs(v-ref[base])
        elif base in last:
            err = abs(v-last[base])
        else:
            err = None
        if err is not None:
            assert err > 0
        print(base,k,v.str(24),err.str(9) if err is not None else "-")
        last[base] = v
    print("Passed at 3584 and 4096 bits. Both coefficient solves agree. Point values and residuals checked.")



if __name__ == "__main__":
    with ctx.workprec(4096):
        main()
