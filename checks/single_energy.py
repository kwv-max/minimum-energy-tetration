"""Arb interval check of the multi-order energy of single-order minimizers.
Run python -B checks/single_energy.py with python-flint 0.9.0.
The output columns use j^4 Y^(2j) ||g^(j)/j!||_2^2, not centered Taylor weights.
"""
from math import comb, factorial
from flint import arb as R, arb_mat as Mat, arb_poly as Poly, ctx
from vertical_sign import setup
from time import perf_counter


def geometry(base):
    _, L, m, Y, *_ = setup(base, 3)
    t = L * Y
    assert 0 < t < R.pi()
    nu = 2 * R.pi() * t / (t*t + (t/t.sin()).log()**2)
    assert Y > 1 and 0 < m < 1 and nu > 4
    return Y, (nu-1)/2


def jet_matrix(k,L):
    # The change of variable w=exp(Lx)-1 gives the jet matrix M.
    Z = Mat(k,k)
    Z[0,0] = L
    for i in range(1,k):
        for j in range(i+1):
            Z[i,j] = ((j*Z[i-1,j-1] if j else 0)+L*(2-i)*Z[i-1,j])/(L*i)
    M = Mat([[comb(j,i)-Z[i,j] for j in range(k)] for i in range(k)])
    return M


def minimum_eliminated(k,L):
    """Eliminate jets 1,...,k, then minimize on the free monomials of degree > k.
    This uses exp(-u)g(exp u) = L g(u/L) to order k-1, independently of jet_matrix.
    Return the polynomial and ||g^(k)/k!||^2, including when the minimum is zero.
    """
    assert isinstance(k,int) and k >= 1
    L = R(L)
    assert L.is_finite() and L > 0
    A = [[R((j-1)**i)/factorial(i) - (L**(1-i) if i == j else 0)
          for j in range(2*k)] for i in range(k)]
    fixed = Mat([row[1:k+1] for row in A])
    free = Mat([[row[0], *row[k+1:]] for row in A])
    # The invertibility of fixed is proved by Single.Matrix.system_unit.
    B = -fixed.solve(free)
    # g[1:k+1] = B(1,y), with y = g[k+1:2*k]. Only its last row enters the cost.
    c = [B[k-1,j] for j in range(k)]
    h = [comb(k+j,k) for j in range(k)]
    def H(i,j):
        return R(h[i]*h[j])/(1+i+j)
    if k > 1:
        gram = Mat([[H(i,j)+c[i]*H(0,j)+c[j]*H(i,0)+c[i]*c[j]
                     for j in range(1,k)] for i in range(1,k)])
        rhs = Mat(k-1,1,[-c[0]*(H(i,0)+c[i]) for i in range(1,k)])
        y = gram.solve(rhs)
        tail = [y[i,0] for i in range(k-1)]
    else:
        tail = []
    coeff = B*Mat(k,1,[1]+tail)
    g = Poly([R(1)]+[coeff[i,0] for i in range(k)]+tail)
    assert all(g[i].is_finite() for i in range(2*k))
    d = Poly([g[k+i]*h[i] for i in range(k)])
    energy = (d*d).integral()(1)
    assert energy.is_finite() and not energy < 0
    return g,energy


def minimum(k,L):
    """Return (g, N), N=((k-1)!)^2/E_k(g), with positive infinity at zero cost."""
    assert isinstance(k,int) and k >= 1
    L = R(L)
    assert L.is_finite() and L > 0
    n = k-1
    M = jet_matrix(k,L)
    # For W=g^(k)/n!, g(0)=1 is equivalent to <K(1-.),W>=-1 if M is invertible.
    try:
        h = M.transpose().solve(Mat(k,1,[1]+[0]*n))
    except ZeroDivisionError:
        # A singular M admits a normalized polynomial of degree < k.
        # Also use this route if the interval solve could not certify invertibility.
        g,cost = minimum_eliminated(k,L)
        if cost == 0:
            return g,R.pos_inf()
        if not cost > 0:
            raise ArithmeticError("Increase precision to distinguish zero energy.")
        return g,1/(k*k*cost)
    K = Poly([comb(n,i)*h[n-i,0] for i in range(k)])
    N = (K*K).integral()(1)
    assert N.is_finite() and N > 0
    b = Mat(k,1,[comb(n,i)*sum(K[j]/(n-i+j+1) for j in range(k))/N
                 for i in range(k)])
    p = M.solve(b)
    assert p[0,0].is_finite() and p[0,0].contains(1)
    W = -K(Poly([1,-1]))*(1/N)
    g = Poly([R(1)]+[p[j,0] for j in range(1,k)]+
             [W[j]/(k*comb(k+j,j)) for j in range(k)])
    return g,N


def spectrum(g,k,Y,N):
    ans = []
    d = g
    for j in range(1,k+1):
        d = d.derivative()*(R(1)/j)
        term = (d*d).integral()(1) * (Y**(2*j)) * (j**4)
        assert term > 0 and term.rel_accuracy_bits() >= 80, (k,j,term.str(5))
        ans.append(term)
    assert (ans[-1]*N).overlaps((Y**(2*k))*k*k)
    return ans


def evaluate(base,k,Y,p):
    ctx.dps = 120+(5 if k <= 128 else 6)*k
    L = R(1) if base=='e' else R(2).log()
    g,N = minimum(k,L)
    if k <= 20:
        independent(k,L,g)
    a = spectrum(g,k,Y,N)
    Q = sum(a)
    ratio = Q.sqrt()/R(k)**p
    return a, Q, ratio

def independent(k,L,g):
    # Direct constrained least squares. Use the forward exponential, not log.
    n = 2*k
    M = Mat(3*k+1,3*k+1)
    for i in range(k,n):
        for j in range(k,n):
            M[i,j] = R(comb(i,k)*comb(j,k))/(i+j-2*k+1)
    M[n,0] = M[0,n] = 1
    for i in range(k):
        for j in range(n):
            c = ((L*j)**i / factorial(i)) if i else R(1)
            if j<=i:
                c -= L**(i-j+1) / factorial(i-j)
            M[n+1+i,j] = M[j,n+1+i] = c
    d = M.solve(Mat(3*k+1,1,[0]*n+[1]+[0]*k))
    for j in range(n):
        assert d[j,0].overlaps(g[j])
        assert d[j,0].rad() < R('1e-30') and g[j].rad() < R('1e-30')


def sweep(orders):
    import json
    for base in ('2','e'):
        Y,p = geometry(base)
        for k in orders:
            t = perf_counter()
            a,Q,r = evaluate(base,k,Y,p)
            assert Q < (17 if base=='2' else 20)
            assert all(a[1] > x for j,x in enumerate(a) if j!=1)
            assert Q.rel_accuracy_bits() >= 100
            row = dict(base=base,k=k,Q=Q.str(22,radius=False),ratio=float(r),
                       passes=bool(Q <= R(k).log()**2),
                       tail=float(sum(a[(k-1)//2:])),sec=round(perf_counter()-t,3),
                       terms=list(map(float,a)))
            assert row['passes'] or Q > R(k).log()**2
            print(json.dumps(row),flush=True)



def projection_check(base,k,Y,*,details=False):
    # Squared Hilbert-Schmidt estimate of the jet reconstruction on the
    # entire W ball. Rows in C use u=1-x, columns use v=1-t.
    ctx.dps = 100+5*k if k<=128 else 120+6*k
    L = R(1) if base == 'e' else R(2).log()
    M = jet_matrix(k,L)
    n = k-1
    A = Mat([[(-1)**r*comb(s,r) for s in range(k)] for r in range(k)])
    inverse = M.inv()
    D = A*inverse
    C = Mat([[D[r,n-h]*comb(n,h) for h in range(k)] for r in range(k)])
    V = Mat([[R(1)/(h+t+1) for t in range(k)] for h in range(k)])
    H = C*V*C.transpose()
    I = C*Mat([[R(1)/(h+t+2) for t in range(2*k)] for h in range(k)])
    g,N = minimum(k,L)
    a = spectrum(g,k,Y,N)
    bound = []
    for j in range(1,k):
        w = [comb(r,j) for r in range(k)]
        f = sum(w[r]*sum(w[s]*H[r,s]/(r+s-2*j+1) for s in range(j,k))
                for r in range(j,k))
        cross = sum(w[r]*I[r,r+n-2*j]/((r+n-2*j+1)*comb(r+n-2*j,r-j))
                    for r in range(j,k))
        raw = f - 2*(-1)**j*w[n]*cross + R(w[n]**2)/((2*(n-j)+1)*(2*(n-j)+2))
        b = raw*(j**4)*Y**(2*j)/N
        assert b > a[j-1] and b.rel_accuracy_bits()>60
        bound.append(b)
    bound.append(a[-1])
    if details:
        return bound,a,g,N,inverse
    return bound,a


def consecutive(orders):
    import json
    for base in ('2','e'):
        Y,p = geometry(base)
        for k in orders:
            b,a = projection_check(base,k,Y)
            D = sum(b)-sum(a)+a[-1]
            L = R(1) if base=='e' else R(2).log()
            prev,_ = minimum(k,L)
            nxt,N1 = minimum(k+1,L)
            an = spectrum(nxt,k+1,Y,N1)
            Delta = an[k-1]/a[-1]-1
            d = nxt-prev
            actual = R(0)
            for j in range(1,k+1):
                d = d.derivative()*(R(1)/j)
                actual += (d*d).integral()(1) * j**4 * Y**(2*j)
            assert 0 < actual < D*Delta
            assert min(x.rel_accuracy_bits() for x in (D,Delta,actual)) > 70
            print(json.dumps(dict(base=base,k=k,D=float(D),Delta=float(Delta),
                                  bound=float((D*Delta).sqrt()),change=float(actual.sqrt()))),
                  flush=True)


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Assertions are required for interval checks.')
    if '--steps' in sys.argv:
        consecutive((5,10,15,20,30,40,56,64,80,96,128))
    else:
        sweep([*range(3,129),160,192,256])
