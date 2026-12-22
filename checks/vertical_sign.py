"""Interval certificate for the real multi-order problem. Python 3 + python-flint.
Run with assertions enabled. No polynomial ansatz for the minimizer."""
from flint import arb as R, arb_mat as Mat, acb as C, acb_mat as CMat, ctx
from math import factorial as fac

def setup(base,k):
    assert k>=3
    ctx.dps=100+9*k
    L=R(1) if base=='e' else R(base).log()
    def f(t): return (t/(L*t.sin())).log()-t*t.cos()/t.sin()
    a,b=R('1.0'),R('1.5')
    assert f(a)<0 and f(b)>0 and b<R.pi()/2
    for _ in range(230):
        t=(a+b)/2
        if f(t)<0:a=t
        else:
            assert f(t)>0
            b=t
    Y=a.union(b)/L
    m=Y*(Y*L).cos()/(Y*L).sin()
    assert m>0 and m<1 and Y>1
    Z=Mat(k,k)
    Z[0,0]=L
    for i in range(1,k):
        for j in range(i+1):
            Z[i,j]=((j*Z[i-1,j-1] if j else R(0)) + L*(2-i)*Z[i-1,j])/(L*i)
    w=[R(j**4)*(R(k**j)/fac(j))**2 for j in range(k+1)]
    M=Mat(2*k,2*k)
    for j in range(2*k-1): M[j,j+1]=1
    for j in range(1,k): M[2*k-1,2*j]=(-1)**(k-j+1)*w[j]/w[k]
    B=Mat(k,2*k)
    I=Mat(k,2*k)
    for i in range(k):
        I[i,i]=1
        for j in range(i+1,k+1):
            B[i,2*j-i-1]=(-1)**(j-i-1)*w[j]
    return k,L,m,Y,Z,M,B,I

def solve(data,rho):
    k,L,m,Y,Z,M,B,I=data
    h=rho/k
    T=(M*(1/h)).exp()
    E=Mat(k,k)
    for i in range(k):
        for j in range(i+1):
            E[i,j]=Z[i,j]*h**(i-j)*fac(i)/fac(j)
    jet=I*T-E*I
    flux=E.transpose()*B*T-B
    sys=Mat(I.tolist()[:1]+jet.tolist()+flux.tolist()[1:])
    rhs=Mat([[1]]+[[0]]*(2*k-1))
    d=sys.solve(rhs)
    return h*(flux*d)[0,0],d

def bracket(data,bits):
    k=data[0]
    target=R(k).log()**2
    a,b=R('0.5'),R('2')
    for _ in range(bits):
        c=(a+b)/2
        val,_=solve(data,c)
        if val<target:a=c
        else:
            assert val>target
            b=c
    assert solve(data,a)[0]<target and solve(data,b)[0]>target
    return a.union(b)

def evaluate(data,rho,t):
    k,L,m,Y,Z,M,B,I=data
    h=rho/k
    val,d=solve(data,rho)
    assert val.contains(R(k).log()**2)
    g=(CMat(M)*(C(m,Y*t)/h)).exp()*CMat(d)
    jets=(M*(m/h)).exp()*d
    P=sum(jets[i,0]*(-1)**(i//2)*(Y*t/h)**i/fac(i) for i in range(0,k,2))
    return g[0,0].real,P,jets[0,0]

def run():
    if not __debug__: raise RuntimeError("Run without -O")
    for base,k in [('2',3),('e',3),('e',5),('e',7),('e',9),('e',13),('3',3),('3',7)]:
        D=setup(base,k)
        rho=bracket(D,110+12*k)
        t=R(999)/1000
        full,poly,mid=evaluate(D,rho,t)
        assert mid>0
        if base in ['e','2'] and k==3:
            assert full < 0 and poly < 0
        if base=='e' and k==3:
            assert R('-0.013399') < full < R('-0.013398')
            assert R('-0.076748') < poly < R('-0.076747')
        if base=='e' and k==7:
            assert full<0<poly
        print(base,k,*(v.str(14) for v in [rho,mid,full,poly]),flush=True)
if __name__=='__main__':
    run()
