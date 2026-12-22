from shared_factors import setup,Mat,comb,R
import sys,json

def ensemble(n,L,u,weights=None):
    # det(I+diag(w) T(n+u))
    x=R(n)+u
    fac=R(1)
    T=Mat(n,n)
    for i in range(n):
        if i:fac*=L/(i+1)
        f=fac if weights is None else fac*weights[i]
        p=x**(i+1)
        for h in range(n):
            T[i,h]=int(i==h)+f*(p-h**(i+1))
    return T

def enumerate_paths(n):
    """At base e, compare all subsets, degrees and transitions to the seam data."""
    from flint import fmpq as Q, fmpq_mat as M, fmpq_poly as P
    from math import factorial
    assert 1<=n<=8
    inv=M([[x**i for i in range(n+1)] for x in range(n+1)]).inv()
    out=[Q(0)]*(n+1)
    for mask in range(1<<n):
        S=[i for i in range(n) if mask>>i&1]
        if S:
            vals=[M([[Q(x**(i+1)-h**(i+1),factorial(i+1)) for h in S] for i in S]).det()
                  for x in range(n+1)]
            pol=P((inv*M([[x] for x in vals])).entries())
            for h in S:
                pol,rem=divmod(pol,P([-h,1]))
                assert not rem
        else:pol=P([1])
        for d,c in enumerate(pol.coeffs()):
            assert c>=0
            if not c:continue
            weight=c*n**d
            for h in S:weight*=n-h
            mass=[Q(1)]
            for a in sorted([n-h for h in S]+[n]*d):
                step=[Q(0)]*(len(mass)+1)
                for s,v in enumerate(mass):
                    assert s+1<=a
                    step[s]+=v*Q(a-s-1,a)
                    step[s+1]+=v*Q(s+1,a)
                mass=step
            for s,w in enumerate(mass):out[s]+=weight*w
    _,_,C,D,_=setup('e',n+1,100)
    for s,x in enumerate(out):
        y=D[n,n]*sum(C[n,i]*comb(n-s,i-s) for i in range(s,n+1))
        assert y.contains(x/sum(out)) and y.rel_accuracy_bits()>80
    print('Exact path enumeration OK, n =',n,flush=True)

def constants():
    from shared_factors import ctx
    from direction_lower import refine
    from single_energy import geometry
    y0,_=geometry('e')
    ctx.dps=80
    t2=R(23)/100
    L2=R(2).log()
    assert -(1-t2).log()/L2<R(1)/2
    q2=L2*t2/((1-t2)*(-(1-t2).log()))
    assert q2.log()-R('0.158')*t2.log() < -R('0.0007')
    assert R('0.00001')*(1-R('0.00001').log())<R('0.00013')
    y=refine(R(1),y0)
    m=y*y.cos()/y.sin()
    R0=(y*y+m*m).sqrt()
    R1=(y*y+(1-m)**2).sqrt()
    p=R(1)/5
    lower=p*(1-p+(1-p)*(1-p).log()+p*p.log())
    upper=R(3)/100*(1+R(2).log())
    assert upper<R(51)/1000<R(59)/1000<lower
    t=R(1)/10000
    r=t/(1-t)
    assert r.exp()-1<R(1)/1000
    assert -(2-r.exp()).log()<R('0.00011')
    assert R('0.00044')-R('0.00011')>R('0.0003')
    assert (1-R('0.001'))*R('0.03')**2/2>R('0.00044')
    assert R('0.00001')*(-t.log())<R('0.0001')
    assert t<R0/R1<1
    beta=(R0/R1).log()/t.log()
    d=R0*(beta*R('0.0003')).exp()
    assert d>R0
    print('base e: R0, D, D/R0:',R0.str(14),d.str(14),(d/R0).str(12),flush=True)

def experiment(base,n):
    assert n>=2
    data=setup(base,n+1,100+4*(n+1))
    Y,L,C,D,_=data
    b=[D[n,n]*sum(C[n,i]*comb(n-s,i-s) for i in range(s,n+1)) for s in range(n+1)]
    assert sum(b).contains(1) and all(v>0 for v in b)
    m=sum((s+1)*v for s,v in enumerate(b))
    v=sum((s+1-m)**2*p for s,p in enumerate(b))
    A=ensemble(n,L,0)
    Z=A.det()
    assert Z>0
    assert (ensemble(n,L,1).det()/Z).overlaps(m)
    assert (2*ensemble(n,L,2).det()/Z).overlaps(v+m*m+m)
    u=2+1/R(n)
    w=[(1+1/R(a))**2/(1+u/a) for a in range(n,0,-1)]
    mix=ensemble(n,L,u,w).det()/Z-m*m
    noise=v-mix
    assert mix>0 and noise>0
    K=A.inv()
    holes=sum(K[h,h] for h in range(n))
    K2=K*K
    countvar=holes-sum(K2[h,h] for h in range(n))
    # nearest neighboring transition of the Bernstein index
    prev=[D[n-1,n-1]*sum(C[n-1,i]*comb(n-1-s,i-s) for i in range(s,n)) for s in range(n)]
    moves=[sum(prev[:s+1])-sum(b[:s+1]) for s in range(n)]
    assert all(0<x and x<y for x,y in zip(moves,prev))
    lo=min([x/y for x,y in zip(moves,prev)],key=float)
    hi=max([x/y for x,y in zip(moves,prev)],key=float)
    fields=dict(mean=m,mean_scaled=m/(n+2),var=v,scaled=v/n,mix=mix,noise=noise,
                ratio=mix/v,holes=holes,countvar=countvar,first=b[0],last=b[-1],lo=lo,hi=hi)
    for key,x in fields.items():
        assert x.rel_accuracy_bits()>70,(key,x)
    return dict(base=base,n=n,**{a:float(x) for a,x in fields.items()})

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    constants()
    for n in range(1,9):enumerate_paths(n)
    for n in map(int,sys.argv[1:]):
        for base in ['2','e']:
            print(json.dumps(experiment(base,n)),flush=True)
