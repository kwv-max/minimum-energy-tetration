"""Continuation from pi/2 to 1.73. Closed balls, including all endpoints.
Run with python -B checks/sector_above.py and python-flint.
"""
from flint import arb as R, ctx
if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def I(t, x, a):
    # Imaginary part of g(x+ia), from the two right-half-plane sine values.
    den = 2*(x.cosh()+a.cos())
    assert den > 0
    u0 = t*((-x).exp()+a.cos())/den
    v = t*a.sin()/den
    u = t-u0
    assert 0 < u < R.pi() and 0 < u0 < R.pi()
    return (u.cos()/u.sin()*v.tanh()).atan() + (u0.cos()/u0.sin()*v.tanh()).atan()


def g(t, x):
    q = t/(1+x.exp())
    return ((t-q).sin()/q.sin()).log()


def data(t):
    p = R.pi()
    D = 2*p-t
    L = t/t.sin()
    A = 1-t*t.cos()/t.sin()
    ell = L.log()
    j = ((t/2).tan()*2/t).log()
    h0 = -(D**2+ell**2).sqrt().log()+(2*p).log()
    v = R(".174")*A
    C = R("1.46")*A*v.sin()/(4*p)+j*v.tan()/p
    b = (h0-j/2-C).exp()*v.cos()
    B = (h0+j/2+C).exp()
    V = ell/D+p*A/(36*R(3).sqrt()*b)
    M = V/V.cos()
    base = h0.exp()
    lo = p*(base-(j/2).expm1()/(j/2))
    hi = t*p/D
    iz = I(t, R(0), 2*t-p)
    Wlo = (p-hi+base*iz)/2
    Whi = (p-lo+B*iz)/2
    amin = (p/2)*(1-B*iz/(p+lo))
    amax = (p-Wlo)/(h0-j/2).exp()
    return dict(A=A, ell=ell, j=j, h0=h0, v=v, C=C, b=b, B=B, D=D, p=p, V=V, M=M, base=base, lo=lo, hi=hi, iz=iz, Wlo=Wlo, Whi=Whi, amin=amin, amax=amax)


def check(t):
    z = data(t)
    p,D,A,ell,j,h0,v,C,b,B,V,M,base,lo,hi,iz,Wlo,Whi,amin,amax = [
        z[x] for x in "p D A ell j h0 v C b B V M base lo hi iz Wlo Whi amin amax".split()]
    assert A < R("1.28") and R(".45") < ell < R(".562") and j < R(".306")
    assert base > R("1.326") and (h0+C).exp() < R("1.46")
    assert b > R("1.08") and B < R("1.686") and M < R(".186")
    assert (p-t)*B < p and lo > 0
    assert Wlo > R("1.04") and Whi < R("1.32") and Whi/base < 1
    assert Wlo > R("3.5")*M*B and amin > R("1.41") and amax < R("1.79")
    assert (h0-R(".0001")-j*(D-amin)/(2*D)).exp()*V.cos() > R("1.21")
    assert t*(-A*(t/2).tan()/(2*t)).exp() > 1
    assert 2*p*t/(t*t+ell*ell) > 3
    delta = 2*p*(t*D-ell**2)/(D**2+ell**2)
    assert p/2 < delta < p
    return z


def constants():
    p=R.pi()
    A=R("1.28")
    e=R(".186")
    assert R("1.46")/(4*p)+p/(36*R(3).sqrt()*R("1.08"))<R(".174")
    assert R("1.46")*A/(4*p)+R("1.46")*R(".306")/(p*R("1.08"))<R(".29")
    ratio=A/(2*(1+R("1.79").cos())-e**2)
    assert ratio.asin() < 1
    err=lambda t: R("1.22")*A*(-R(t)).exp()
    assert 1/((1-(-R(3)).exp())**2-A*(-R(3)).exp()) < R("1.22")
    assert err(3)+R(".562") < R(".64")
    assert err("3.5") < R(".048") and err("3.9") < R(".032")
    assert -A/(2+A)*(1-(2+A)*(-R("2.15")).exp()).log() < R(".19")
    assert 2*p-R("3.46")-R(".19") > p/R("1.21")
    assert (1-R(".16"))*(R(7)/3)**R(".4")*A/8 < R(".2")
    assert (R(".6")*p).sin() > R(".94")
    assert R("1.326")*(-R(".0001")-R(".2")*(-R("1.4")).exp()/R(".94")).exp() * (
        e.cos()-R(".033")) > R("1.18")
    assert 2*p-R("3.46")-R(".081") > p/R("1.18")+R(".034")*R("1.23")
    assert (-p/e).exp() < R(".000001")


def run(bits, n, k):
    ctx.prec = bits
    constants()
    p=R.pi()
    upper=R("1.73")
    for i in range(n):
        t = p/2+(upper-p/2)*(R(i)/n).union(R(i+1)/n)
        try:
            z=check(t)
        except AssertionError:
            print("scalar",t.str(12), i)
            raise
    for i in range(k):
        t=p/2+(upper-p/2)*(R(i)/k).union(R(i+1)/k)
        z=data(t)
        amin, W, B, M = [z[l] for l in ("amin","Wlo","B","M")]
        for j in range(k):
            x=R("2.15")*(R(j)/k).union(R(j+1)/k)
            try:
                rem=t-I(t,x,amin)
                assert rem > 0
                lhs=I(t,x,rem)
                rhs=W/B-M*g(t,g(t,x))
                assert lhs < rhs
            except AssertionError:
                print("central",t.str(12),x.str(12),i,j,lhs,rhs)
                raise
    a=(upper/upper.sin()*( -upper*upper.cos()/upper.sin()).exp()).exp()
    assert a>10
    print(bits, n, k*k, "passed. a(1.73) =", a.str(16), flush=True)


if __name__ == "__main__":
    run(128,1024,128)
    run(192,2048,256)
