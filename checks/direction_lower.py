"""Lower bound on the true worst amplification using the observed direction.
Run python -B checks/direction_lower.py [2|e] [orders...]. Needs python-flint.
"""
import json
import sys
from math import comb
from single_energy import R, ctx, Mat, Poly, geometry, minimum, jet_matrix
from projection_modes import legendre
from actual_direction import energy


def refine(L, Y):
    # The final bracket is checked by monotonicity, independently of Newton.
    t = (L*Y).mid()
    def f(t):
        return (t/(L*t.sin())).log()-t*t.cos()/t.sin()
    for _ in range(7):
        t = (t-f(t)*t/((1-t*t.cos()/t.sin())**2+t*t)).mid()
    err = R(10)**(-ctx.dps+15)
    a,b = t-err,t+err
    assert 0<a<b<R.pi()/2 and f(a)<0<f(b)
    return a.union(b)/L


def certificate(base,k):
    Y0,_=geometry(base)
    ctx.dps=120+6*k if k<=128 else 160+7*k
    L=R(2).log() if base=='2' else R(1)
    Y=refine(L,Y0)
    assert Y.overlaps(Y0)
    g,N=minimum(k,L)
    g1,_=minimum(k+1,L)
    h=g1-g
    n=k-1
    M=2*k+1
    weights=[j**4*Y**(2*j) for j in range(1,k+1)]
    A2=energy(h,weights)
    # z_i = <h,x^i>_Q. Reversed coefficient convolution with the moments 1/(r+1).
    z=[R(0)]*(M+1)
    V=Poly([R(1)/(r+1) for r in range(2*M+1)])
    for j,w in enumerate(weights,1):
        m=M-j
        s=Poly([h[M-r]*comb(M-r,j) for r in range(m+1)])*V
        for i in range(j,M+1):
            z[i]+=w*comb(i,j)*s[m+i-j]
    assert sum(z[i]*h[i] for i in range(M+1)).overlaps(A2)
    dot=sum(z[i]*g[i] for i in range(2*k))
    v=jet_matrix(k,L).inv().transpose()*Mat(k,1,[z[0]-dot]+z[1:k])
    K=Poly([v[n-i,0]*comb(n,i) for i in range(k)])(Poly([1,-1]))
    # Restrict the adjoint vector to Legendre modes of degree at most k+1.
    adj=[]
    check=R(0)
    u=Poly([h[k+i]*k*comb(k+i,i) for i in range(k+2)])
    for l in range(k+2):
        p=legendre(l)
        val=sum(p[i]*z[k+i]/(k*comb(k+i,i)) for i in range(l+1))-(K*p).integral()(1)
        adj.append(val**2)
        check+=val*(u*p).integral()(1)
    assert check.overlaps(A2)
    b=weights[-1]/(k*k)
    result=sum(adj)/(A2*b)
    frac=sum(adj[:16])/sum(adj)
    realized=A2/(b*(u*u).integral()(1))
    assert result > realized > 0
    assert min(x.rel_accuracy_bits() for x in (result,frac,realized,check))>60
    return dict(base=base,k=k,worst_lower=float(result),realized=float(realized),
                adjshare=float(frac),A2=float(A2))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for base in ([sys.argv[1]] if len(sys.argv)>1 else ['2','e']):
        for k in (list(map(int,sys.argv[2:])) or [64,96,128,160,192]):
            print(json.dumps(certificate(base,k)),flush=True)
