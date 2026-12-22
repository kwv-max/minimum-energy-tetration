"""Split D_k by shifted Legendre input and by output derivative. python-flint 0.9.0."""
import json
from math import comb, factorial
from single_energy import R, Mat, Poly, ctx, geometry, minimum, jet_matrix, projection_check


def legendre(l):
    return Poly([(-1)**(l-i)*comb(l,i)*comb(l+i,i) for i in range(l+1)]) * R(2*l+1).sqrt()


def scenario(base,k):
    Y,_ = geometry(base)
    b,a = projection_check(base,k,Y)
    d = [x-y for x,y in zip(b[:-1],a[:-1])]
    q = a[-1]
    D = sum(d)+q
    ctx.dps = 120+5*k
    n = k-1
    L = R(1) if base=='e' else R(2).log()
    g,N = minimum(k,L)
    g1,N1 = minimum(k+1,L)
    u = (g1-g).derivative()
    for j in range(1,k):
        u = u.derivative()*(R(1)/j)
    delta = N*(u*u).integral()(1)
    F = jet_matrix(k,L).inv()
    trace, power, constants = [],[],[]
    resp = [R(0) for j in d]
    y0, high_u = Poly([]), Poly([])
    for l in range(k+2):
        P = legendre(l)
        # For the tiny top modes, use triangularity and compare to quadrature.
        coeff = (u*P).integral()(1)
        if l >= k:
            top = u[k+1]/legendre(k+1)[k+1]
            exact = top if l==k+1 else (u[k]-top*legendre(k+1)[k])/P[k]
            assert coeff.overlaps(exact)
            coeff = exact
        power.append(N*coeff**2)
        if l >= k:
            high_u += P*coeff
            continue
        def moment(h):
            if h<l:
                return R(0)
            return (-1)**l*R(2*l+1).sqrt()*factorial(h)**2/(factorial(h-l)*factorial(h+l+1))
        rhs = Mat(k,1,[-comb(n,i)*moment(n-i) for i in range(k)])
        c = F*rhs
        constants.append(c[0,0]**2)
        x = Poly([c[i,0] for i in range(k)]+[P[j]/(k*comb(k+j,j)) for j in range(l+1)])
        x = x - g*c[0,0]
        assert x[0].contains(0)
        y0 += x*coeff
        terms = []
        for j in range(1,k):
            x = x.derivative()*(R(1)/j)
            val = (x*x).integral()(1)*j**4*Y**(2*j)/N
            terms.append(val)
            resp[j-1] += val
        trace.append(sum(terms))
    assert sum(constants).overlaps(N)
    assert delta.overlaps(sum(power))
    hi = sum(d)-sum(trace)
    r = 1/(4*Y**2)
    assert 0 < hi < q*k*r/(1-r), (base,k,hi.str(5))
    assert all(t>=0 and t.rel_accuracy_bits()>40 for t in trace)
    assert all(t>0 and t.rel_accuracy_bits()>40 for t in d)
    h = Poly([0]*k+[high_u[j]/(k*comb(k+j,j)) for j in range(k+2)])
    assert all((h+y0-g1+g)[j].contains(0) for j in range(2*k+2))
    lo = y0
    tot = g1-g
    vals = [R(0)]*3
    for j in range(1,k+1):
        scale = j**4*Y**(2*j)
        h,lo,tot = [z.derivative()*(R(1)/j) for z in (h,lo,tot)]
        for i,z in enumerate((h,lo,tot)):
            vals[i] += scale*(z*z).integral()(1)
    top1 = R((k+1)**2)*Y**(2*(k+1))/N1
    assert vals[0] < top1*r/(1-r)
    assert vals[1] < (sum(trace)+q)*sum(power[:k])
    assert vals[2] < D*delta
    for x in (D,hi,delta,*vals):
        assert x.rel_accuracy_bits()>60, (base,k,x.str(7),x.rel_accuracy_bits())
    # Rigorously locate peaks and certify that low input rows dominate at k=128.
    for series in (trace,d+[q]):
        peak=max(range(len(series)),key=lambda idx:float(series[idx]))
        assert all(series[peak]>term for i,term in enumerate(series) if i!=peak)
    if k==128:
        assert sum(trace[:16]) > R('0.99')*D
        assert hi/D < R('2e-22')
    def norm(values):
        return list(map(float,values))
    return dict(base=base,k=k,D=float(D),q=float(q),delta=float(delta),
                high=float(hi),upper=float(top1*r/(1-r)),energies=norm(vals),
                trace=norm(trace),power=norm(power),out=norm(d+[q]))


if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    orders=list(map(int,sys.argv[1:])) or [5,8,12,16,24,32,48,64,80,96,128]
    for k in orders:
        for base in ['2','e']:
            print(json.dumps(scenario(base,k)),flush=True)
