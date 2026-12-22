"""Arb comparison of trace bound and realized change. Run with python -B."""
from math import comb, factorial
from time import perf_counter
import json
import sys
from single_energy import R, ctx, Poly, Mat, geometry, projection_check, minimum
from projection_modes import legendre


def energy(h, weights):
    ans = R(0)
    for j, w in enumerate(weights, 1):
        h = h.derivative() * (R(1)/j)
        ans += w*(h*h).integral()(1)
    return ans


def audit(base, k, modes=16):
    assert k >= modes and base in ('2','e')
    Y, _ = geometry(base)
    b,a,g,N,F = projection_check(base,k,Y,details=True)
    L = R(1) if base=='e' else R(2).log()
    nxt, N1 = minimum(k+1,L)
    n = k-1
    J = 1
    while (J+1)**3 <= k:
        J += 1
    weights = [j**4*Y**(2*j) for j in range(1,k+1)]
    diff = nxt-g
    actual = energy(diff,weights)
    # k-th derivatives divided by (k-1)!.
    def W(h):
        return Poly([h[k+i]*(k*comb(k+i,i)) for i in range(k+2)])
    w,u = W(g), W(diff)
    norm2 = (u*u).integral()(1)
    assert (w*u).integral()(1).contains(0)
    delta = N*norm2
    assert delta.overlaps(N*(W(nxt)**2).integral()(1)-1)
    q = a[-1]
    out = [v-t for v,t in zip(b[:-1],a[:-1])]
    D = sum(out)+q
    limit = D*delta
    assert 0 < actual < limit
    # Enclose E_k ||U||^2 by removing the low output and bounding the high input.
    r = 1/(4*Y**2)
    e_hi = sum(out[J:])*delta
    e_err = q*k*r/(1-r)*delta
    assert e_hi > e_err
    E = (e_hi-e_err).union(e_hi)
    norm = norm2.sqrt()
    coeffs, gains, responses = [],[],[]
    low = Poly([])
    for l in range(modes):
        P = legendre(l)
        coeff = (u*P).integral()(1)
        coeffs.append(coeff/norm)
        def moment(h):
            if h < l:
                return R(0)
            return (-1)**l*R(2*l+1).sqrt()*factorial(h)**2/(factorial(h-l)*factorial(h+l+1))
        c = F*Mat(k,1,[-comb(n,i)*moment(n-i) for i in range(k)])
        x = Poly([c[i,0] for i in range(k)]+[P[j]/(k*comb(k+j,j)) for j in range(l+1)])
        x = x - g*c[0,0]
        assert x[0].contains(0)
        # x = T Pi P_l. Projection subtracts the normalized minimum times the start value.
        gain = energy(x,weights)/N
        gains.append(gain)
        low += x*coeff
        responses.append(gain*N*coeff**2)
    part = sum(c**2 for c in coeffs)
    coherent = energy(low,weights)
    residual = energy(diff-low,weights)
    incoherent = sum(responses)
    assert 0 < part < 1 and 0 < residual <= limit*(1-part)
    cross = (actual-coherent-residual)/2
    assert cross**2 <= coherent*residual
    amplification = D/q
    lower = actual/(delta*q)
    assert lower < amplification
    fields = dict(Q=sum(a),q=q,D=D,delta=delta,A2=actual,bound=limit,
                  Eupper=e_hi,Eerror=e_err,amp=amplification,realGain=lower,
                  utilization=actual/limit,norm=norm,share=part,
                  share45=coeffs[4]**2+coeffs[5]**2,block=coherent,
                  diagonal=incoherent,interference=coherent/incoherent,
                  residual=residual/actual,netCross=2*cross/actual)
    assert E > 0
    for name,v in fields.items():
        assert v.rel_accuracy_bits() > 55, (base,k,name,v.str(6))
    assert min(v.rel_accuracy_bits() for v in coeffs+gains+responses)>55
    return dict(base=base,k=k,J=J,prec=ctx.dps,
                **{name:float(v) for name,v in fields.items()},
                fullQ=sum(a).str(22,radius=False),
                signed=[float(v) for v in coeffs],
                raw=[float(v*norm) for v in coeffs],
                diagonal_terms=[float(v) for v in responses],
                gain=[float(v/q) for v in gains])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for base in ([sys.argv[1]] if len(sys.argv)>1 else ['2','e']):
        for k in (list(map(int,sys.argv[2:])) or [64,96,128,160,192]):
            t=perf_counter()
            row=audit(base,k)
            print(json.dumps(dict(row,seconds=round(perf_counter()-t,2))),flush=True)
