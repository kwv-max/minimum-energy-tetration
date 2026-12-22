"""Interval checks of the high derivative band and the remaining weighted tail.
python -B checks/middle_tail.py 2 320   (or e)
"""
import sys,json
from seam_columns import setup,shapes,corrections,refine,Poly,R,comb,ctx
from single_energy import geometry,minimum


def parameters(base):
    Y0,_=geometry(base)
    ctx.dps=110
    L=R(2).log() if base=='2' else R(1)
    Y=refine(L,Y0)
    th=L*Y
    m=Y*th.cos()/th.sin()
    nu=2*R.pi()*th/(th**2+(th/th.sin()).log()**2)
    D=(Y**2+m.min(1-m)**2).sqrt()
    den,alpha=(310,65) if base=='2' else (280,57)
    if base=='2':
        R0=(m*m+Y*Y).sqrt()
        R1=((1-m)**2+Y*Y).sqrt()
        u=R(1)/4
        q=L*u/((1-u)*(-(1-u).log()))
        t=R1/R0
        assert u<t<1 and u<q<1 and -(1-u).log()/L<R(1)/2
        D=R1/q**(t.log()/u.log())
    delta=R(1)/den
    c=R(351)/100
    margin=(Y/D).log()+(1+delta).log()+delta*(c/(delta*Y)).log()
    assert 1<Y<D<c and nu>4 and 0<m<1
    assert 1-th/R.pi()>R(alpha)/100
    assert margin<0 and R(den-1)/(den-2)<R(101)/100
    print(json.dumps(dict(base=base,den=den,alpha=alpha,margin=margin.str(13),nu=nu.str(13),
                          critical=(1-th/R.pi()).str(13),D=D.str(13))),flush=True)
    return den,alpha,nu


def cutoff(k,alpha):
    # Integer root, exact even when k**(alpha/100) is an integer
    a,b=0,k+1
    z=k**alpha
    while b>a+1:
        m=(a+b)//2
        if m**100<=z:a=m
        else:b=m
    return a


def run(base,n):
    den,alpha,nu=parameters(base)
    if n==0:return
    data=setup(base,n,100+4*n)
    H=corrections(data)
    L=data[1]
    Y=refine(L,data[0])
    m=Y*(L*Y).cos()/(L*Y).sin()
    P=Poly([1])
    for k in range(1,n+1):
        r,_,V=shapes(data,k)
        P+=r*V
        # Test the determinant bound on a wider range than is needed.
        for h in range(1,(k-1)//2+1):
            vmax=comb(k-1,h)*(1+R(k-1)/(k-1-h))**(h-1)
            assert abs(V[k-h])<vmax
        if k not in {16,32,64,96,128,160,192,224,256,288,320,n} or k<8: continue
        G=P+r*H[k]
        a=G(Poly([m,Y])).coeffs()
        J=cutoff(k,alpha)
        hi=k-k//den
        mid=sum((abs(a[j])/R(j+1)**(nu-1) for j in range(J+1,hi)),R(0))
        upper=sum((abs(a[j]) for j in range(hi,k)),R(0))
        assert mid.rel_accuracy_bits()>65
        assert upper.is_zero() or upper.rel_accuracy_bits()>65
        print(json.dumps(dict(base=base,k=k,J=J,hi=hi,mid=float(mid),high=float(upper),
                              aJ=float(abs(a[J+1])))),flush=True)


def direct(base,k):
    den,alpha,nu=parameters(base)
    Y0,_=geometry(base)
    ctx.dps=160+7*k
    L=R(2).log() if base=='2' else R(1)
    Y=refine(L,Y0)
    m=Y*(L*Y).cos()/(L*Y).sin()
    g,_=minimum(k,L)
    a=g(Poly([m,Y])).coeffs()
    J=cutoff(k,alpha)
    hi=k-k//den
    blocks=[]
    i=J+1
    while i<hi:
        u=min(hi,2*i)
        total=sum(abs(a[j])/R(j+1)**(nu-1) for j in range(i,u))
        assert total.rel_accuracy_bits()>65
        blocks.append((i,u-1,total))
        i=u
    value=sum(z for i,u,z in blocks)
    print(json.dumps(dict(base=base,k=k,J=J,hi=hi,mid=float(value),
                          blocks=[(i,u,float(z),float(z/value)) for i,u,z in blocks])),flush=True)


if __name__=="__main__":
    base,n=sys.argv[1],int(sys.argv[2])
    if not __debug__ or base not in ('2','e') or n<0:raise ValueError('Use base 2 or e and n >= 0')
    if '--direct' in sys.argv:
        if n<8:raise ValueError('Direct comparison requires n >= 8')
        direct(base,n)
    else:
        run(base,n)
