"""Interval tests of the shifted disk and real correction for single-order minimizers.
python -B checks/shifted_disk.py 2 290 [32 64 ...]  (also e)
"""
import sys,json
from flint import arb as R, acb, acb_poly
from seam_columns import setup, corrections, shapes, refine, Poly, pole


def norm(p,c,r):
    q=p(Poly([c,r]))
    return sum(map(abs,q.coeffs()),R(0))


def solve(base,n,orders):
    data=setup(base,n,100+4*n)
    H=corrections(data)
    L=data[1]
    Y=refine(L,data[0])
    m=Y*(L*Y).cos()/(L*Y).sin()
    P=acb(m,Y)
    c=R(1)/(3 if base=='2' else 5)
    d=abs(P-c)
    h=R(1)/2
    assert 0<c<h and 0<m<1 and Y>1 and abs(P)-c<d
    Pk=Poly([1])
    prior=R(1)
    top=R(1)
    peak=R(0)
    block=R(0)
    start=1
    for k in range(1,n+1):
        r,_,V=shapes(data,k)
        g=V*r
        fixed=norm(g,c,d)
        last=norm(g+H[k]*r,c,d)
        upper=prior+last
        assert upper.rel_accuracy_bits()>80
        if upper>top:
            top=upper
        else:
            assert upper<=top
        block+=fixed
        Pk+=g
        G=Pk+H[k]*r
        # Only the Taylor coefficients below k at m enter the second criterion.
        coeff=G(Poly([m,Y])).coeffs()[:k]
        norm2=sum((abs(v)/(i+1)**2 for i,v in enumerate(coeff)),R(0))
        assert norm2.rel_accuracy_bits()>65
        peak=peak.max(norm2)
        if k in orders:
            vp=acb_poly(V)(P)
            K=pole(data,k,P)
            assert abs(K)>0 and abs(vp)>0
            actual=norm(G,c,d)
            assert actual<=upper and abs(vp*r)<=fixed
            fields=dict(sum2=norm2,peak2=peak,arc=abs(vp*r),coefficient=abs(r/K),product=abs(K*vp),
                        v=fixed,last=last,upper=upper,shift=actual,center=norm(g,m,Y),
                        realH=norm(H[k]*r,h,h),avg=block/(k-start+1),maxUpper=top)
            for name,v in fields.items():
                assert v.rel_accuracy_bits()>65,(name,k,v.str(6))
            yield dict(base=base,k=k,start=start,**{a:float(x) for a,x in fields.items()})
            block=R(0)
            start=k+1
        prior+=fixed


if __name__=='__main__':
    base=sys.argv[1]
    n=int(sys.argv[2])
    orders=set(map(int,sys.argv[3:])) or {n}
    if not __debug__ or base not in ('2','e') or not all(3<=k<=n for k in orders):
        raise ValueError('Expected 2 or e, n >= 3, and orders 3 to n, with assertions enabled')
    for row in solve(base,n,orders):
        print(json.dumps(row),flush=True)
