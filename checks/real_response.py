"""Test the real L2 response on V_(k+1), which satisfies k homogeneous seams."""
from shared_factors import setup, shapes, sq, R
from direction_lower import refine
import sys,json

def test(base,orders):
    n=max(orders)+1
    data=setup(base,n,4*n+140)
    L=data[1]
    Y=refine(L,data[0])
    theta=L*Y
    nu=2*R.pi()*theta/(theta**2+(theta/theta.sin()).log()**2)
    for k in orders:
        _,_,V=shapes(data,k+1)
        c=V[k]
        # V^(k)/k! = c + (k+1)x
        h=(c+(R(k+1)/2))**2+R((k+1)**2)/12
        lower=(sq(V)/h).sqrt()/Y**k
        normalized=lower/R(k)**(nu+R(9)/4)
        assert V(0).contains(0) and V(1).contains(0) and normalized.rel_accuracy_bits()>60
        print(json.dumps(dict(base=base,k=k,lower=lower.str(9),ratio=normalized.str(9))),flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError('Enable assertions')
    for base in ('e','2'):test(base,list(map(int,sys.argv[1:])))
