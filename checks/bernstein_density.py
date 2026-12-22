"""Check the positive Bernstein expansion of the Peano density.
Run python -B checks/bernstein_density.py 2 96 or replace 2 by e.
"""
from shared_factors import setup, shapes, R, Poly, comb
from seam_columns import pole,refine,acb
import sys,json


def check(base,n):
    data=setup(base,n,100+4*n)
    L,C,D=data[1:4]
    Y=refine(L,data[0])
    P=acb(Y*(L*Y).cos()/(L*Y).sin(),Y)
    for j in range(1,n+1):
        _,p,_=shapes(data,j)
        h=j-1
        # p(1-x) = j * sum_s b_s binom(h,s) (1-x)^s x^(h-s)
        b=[D[h,h]*sum(C[h,i]*comb(h-s,i-s) for i in range(s,h+1))
           for s in range(j)]
        assert all(a>0 and a.rel_accuracy_bits()>75 for a in b)
        assert sum(b).contains(1)
        for s in range(j):
            coefficient=sum((-1)**(s-u)*comb(h,u)*comb(h-u,s-u)*b[h-u] for u in range(s+1))
            assert (j*coefficient).overlaps(p[s])
        z=sum(b[s]/(P**(j-s)*(P-1)**(s+1)) for s in range(j))
        assert z.overlaps(pole(data,j,P)) and z.rel_accuracy_bits()>72
    print(json.dumps(dict(base=base,orders=n,weights=n*(n+1)//2,
                          K=float(abs(z)),max_weight=float(max(b,key=float)))))


if __name__=='__main__':
    base=sys.argv[1]
    n=int(sys.argv[2])
    if not __debug__ or base not in ('2','e') or n<1:
        raise ValueError('Expected 2 or e and a positive integer, with assertions enabled')
    check(base,n)
