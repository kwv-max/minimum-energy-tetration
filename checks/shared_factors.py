"""Common triangular factors of the jet conditions. Requires python-flint 0.9."""
from math import comb
from flint import arb as R, arb_mat as Mat, arb_poly as Poly, ctx
from single_energy import jet_matrix,geometry
import json,sys,time


def factors(A, approx=False):
    # C A D = I, C unit lower triangular, D upper triangular.
    if approx:
        A=A.mid()
    n=A.nrows()
    if n==1:
        assert not A[0,0].contains(0)
        return Mat([[1]]),Mat([[1/A[0,0]]])
    h=n//2
    a=A.tolist()
    c,d=factors(Mat([row[:h] for row in a[:h]]),approx)
    b=Mat([row[h:] for row in a[:h]])
    f=Mat([row[:h] for row in a[h:]])
    t=Mat([row[h:] for row in a[h:]])
    u=d*(c*b)
    v=(f*d)*c
    g,j=factors(t-f*u,approx)
    return (Mat([row+[0]*(n-h) for row in c.tolist()]+
                [x+y for x,y in zip((-g*v).tolist(),g.tolist())]),
            Mat([x+y for x,y in zip(d.tolist(),(-u*j).tolist())]+
                [[0]*h+row for row in j.tolist()]))


def sq(p):
    return (p*p).integral()(1)


def setup(base,n,prec):
    Y,_=geometry(base)
    ctx.dps=prec
    L=R(1) if base=='e' else R(2).log()
    M=jet_matrix(n+1,L).tolist()[:n]
    B=Mat([row[1:] for row in M])
    # Midpoints only generate a preconditioner. Refactor its interval residual.
    C0,D0=factors(B,True)
    C0,D0=C0.mid(),D0.mid()
    assert all(D0[i,i]!=0 for i in range(n))
    Cr,Dr=factors((C0*B)*D0)
    C,D=Cr*C0,D0*Dr
    e=C*Mat([[row[0]] for row in M])
    eye=(C*B)*D
    assert all(eye[i,j].contains(int(i==j)) for i in range(n) for j in range(n))
    return Y,L,C,D,e


def shapes(data,j):
    Y,L,C,D,e=data
    d=D[j-1,j-1]
    r=-d*e[j-1,0]
    assert d>0
    # All densities are stored in the variable 1-x.
    p=Poly([j*d*comb(j-1,h)*C[j-1,j-1-h] for h in range(j)])
    V=Poly([0]+[D[i,j-1]/d for i in range(j)])
    assert p.integral()(1).contains(1) and V[j].contains(1)
    return r,p,V


def pair(data,k):
    Y=data[0]
    a,p,V=shapes(data,k)
    b,q,W=shapes(data,k+1)
    s,t=sq(p),sq(q)
    # F(x) = integral_0^x q(1-u) du viewed as a polynomial in 1-x.
    F=1-q.integral()
    mu=(p*F).integral()(1)
    left=(1-p*(1/s))*k
    right=(F-mu)*(k*(k+1)/t)
    d11=sq(left)
    d22=sq(right)
    d12=(left*right).integral()(1)
    total=sq(left*a+right*b)
    assert total.overlaps(a*a*d11+2*a*b*d12+b*b*d22)
    assert d11.overlaps(k*k*(1-1/s))
    assert d11>0 and d22>0 and d11*d22>d12*d12
    cost=(k*a)**2/s
    top=k*k*Y**(2*k)
    fields=dict(r=a,next_r=b,s=s,t=t,first=a*a*d11,second=b*b*d22,
                cross=2*a*b*d12,cos=d12/(d11*d22).sqrt(),
                u2=total,cost=cost,weighted=total*top,q=cost*top,
                ratio=total/(a*a*d11+b*b*d22))
    for name,value in fields.items():
        assert value.rel_accuracy_bits()>60,(k,name,value.str(4))
    return dict(k=k,**{name:float(value) for name,value in fields.items()})


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Interval checks require assertions')
    base=sys.argv[1] if len(sys.argv)>1 else '2'
    n=int(sys.argv[2]) if len(sys.argv)>2 else 194
    prec=int(sys.argv[3]) if len(sys.argv)>3 else 100+4*n
    data=setup(base,n,prec)
    for k in range(3,n):
        print(json.dumps(dict(base=base,**pair(data,k))),flush=True)
