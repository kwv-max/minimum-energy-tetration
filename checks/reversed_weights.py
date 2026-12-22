"""Interval test of the reversed Bernstein weights through the first omitted coefficient."""
from shared_factors import setup,shapes,ctx,R,comb
from flint import arb_series as Series
import sys,json


def verify(base,n):
    data=setup(base,n,110+4*n)
    _,L,C,D,_=data
    for j in (i for i in [2,3,4,5,8,12,16,24,32,48,64,96,128] if i<=n):
        h=j-1
        r,_,_=shapes(data,j)
        b=[D[h,h]*sum(C[h,i]*comb(h-s,i-s) for i in range(s,h+1))
           for s in range(j)]
        assert all(x>0 for x in b) and sum(b).contains(1)
        ctx.cap=j
        u=Series([0,1])
        T=Series([R(1)/(i+1) for i in range(j)])
        z=u*T/L
        phi=1/((1-u)*T)
        rhs=L**(j-2)*phi**j*(1-u)/(1-z)*Series(b)(-z/(1-z))
        assert rhs.prec>=j
        for i in range(j-1):
            assert rhs[i].overlaps(b[h-i]) and rhs[i].rel_accuracy_bits()>70
        residual=L*(b[0]-rhs[h])
        assert residual.overlaps(r) and residual.rel_accuracy_bits()>60
        t=R(1)/4
        value=sum(b[s]*t**(h-s) for s in range(j))
        if base=='2':
            z0=-(1-t).log()/L
            q=L*t/((1-t)*(-(1-t).log()))
            assert value<((1+t)/(L**2*(1-z0))+1/t)*q**j
        print(json.dumps(dict(base=base,k=j,r=float(r),rev=float(value))),flush=True)


if __name__=='__main__':
    if not __debug__: raise ValueError('Use assertions')
    for label in ('2','e'):
        verify(label,int(sys.argv[1]) if len(sys.argv)>1 else 128)
