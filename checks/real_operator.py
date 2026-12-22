"""Uniform bound on the radius around a single-order minimizer. Run with assertions."""
from shared_factors import setup, Mat, R, comb, shapes, sq
from direction_lower import refine
from single_energy import minimum
import sys,json

def test(data,base,k):
    Y0,L,C,D,e=data
    Y=refine(L,Y0)
    def top(A):
        return Mat([row[:k] for row in A.tolist()[:k]])
    M=top(D)*top(C)
    T=Mat([[-k*comb(k-1,i)*M[j,i] for i in range(k)] for j in range(k)])
    H=Mat([[R(1)/(2*k-1-i-j) for i in range(k)] for j in range(k)])
    U=T*H*T.transpose()
    s=U[k-1,k-1]
    assert s>=1 and s<=k
    V=Mat([[U[i,j]-U[i,k-1]*U[j,k-1]/s for j in range(k-1)] for i in range(k-1)])
    integ=sum(V[i,j]/(i+j+3) for i in range(k-1) for j in range(k-1))
    center=sum(V[i,j]/(2**(i+j+2)) for i in range(k-1) for j in range(k-1))
    assert center.rel_accuracy_bits()>50 and integ.rel_accuracy_bits()>50
    yr=Y**k
    r,p,_=shapes(data,k)
    b,q,_=shapes(data,k+1)
    assert s.overlaps(sq(p))
    assert all((-T[k-1,k-1-j]).overlaps(p[j]) for j in range(k))
    F=1-q.integral()
    mu=(p*F).integral()(1)
    delta=r*(1-p*(1/s))+b*(F-mu)*((k+1)/sq(q))
    dist=sq(delta).sqrt()
    if k<=32:
        g,_=minimum(k,L)
        g1,_=minimum(k+1,L)
        d=g1-g
        for i in range(1,k+1):d=d.derivative()*(R(1)/i)
        assert sq(d).sqrt().overlaps(dist)
        assert dist.rel_accuracy_bits()>60
    beta=k*integ.sqrt()+k/R(2*k-1).sqrt()
    near=beta*abs(r)/s.sqrt()
    adjacent=beta*dist
    lower=(center.sqrt()-k/R(2*k-1).sqrt()*(R(1)/2)**(R(k)-R(1)/2))/yr
    for v in (near,adjacent,lower):assert v.rel_accuracy_bits()>50
    if k==192:
        bound=R('7.05e-22') if base=='2' else R('4.55e-17')
        assert near<bound
    print(json.dumps(dict(base=base,k=k,lower=float(lower),L2=float(integ.sqrt()/yr),
        radius=near.str(10),adjacent=adjacent.str(10),cost_ratio=float((dist/abs(r))**2*s+1))),flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError('Enable assertions')
    orders=list(map(int,sys.argv[1:]))
    n=max(orders)+1
    for base in ['2','e']:
        data=setup(base,n,6*n+120)
        for k in orders:test(data,base,k)
