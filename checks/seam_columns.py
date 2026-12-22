"""Two-column formula for adjacent single-order minimizers. Python + python-flint."""
from shared_factors import setup, shapes, pair, Poly, R, Mat, ctx, comb, sq
import json,sys
from flint import acb
from direction_lower import refine


def corrections(data):
    # H_j has zero start and homogeneous seam through j-1.
    Y,L,C,D,e=data
    n=C.nrows()
    tail=[None]
    rhs=Mat(n,n)
    for j in range(1,n+1):
        _,p,_=shapes(data,j)
        z=p*(1/sq(p))-1
        # coefficient of degree j in H_j and above, after j integrations
        zx=z(Poly([1,-1]))
        tail.append([zx[h]/comb(j+h,h) for h in range(j)])
        moments=Poly([z[j-1-i] for i in range(j)])*Poly([R(1)/(u+1) for u in range(2*j)])
        for i in range(j):
            rhs[i,j-1]=-j*comb(j-1,i)*moments[2*j-2-i]
    mid=C*rhs
    for j in range(n):
        assert mid[j,j].contains(0)
        for i in range(j,n):
            mid[i,j]=0
    coeff=D*mid
    return [None]+[Poly([0]+[coeff[i,j-1] for i in range(j-1)]+tail[j]) for j in range(1,n+1)]


def gram(X,Z,k,Y):
    xx,zz,xz=R(0),R(0),R(0)
    for j in range(1,k+1):
        X=X.derivative()*(R(1)/j)
        Z=Z.derivative()*(R(1)/j)
        w=j**4*Y**(2*j)
        xx+=w*sq(X)
        zz+=w*sq(Z)
        xz+=w*(X*Z).integral()(1)
    return xx,zz,xz


def pole(data,j,P):
    # rho_j(1/(P-x)): subtract the first j Taylor terms at x=0.
    # The remainder x^j/(P^j*(P-x)) has zero left jets.
    L,C,D=data[1:4]
    w=1/(P-1)
    t=acb(0)
    direct=acb(0)
    tail=acb(0)
    # Independently form the coefficients of 1/(P-log(1+w)/L).
    # h'(w) = h(w)^2/(L*(1+w)), or use the reciprocal series.
    from flint import acb_poly
    poly=acb_poly([P]+[(-1)**i/(i*L) for i in range(1,j)])
    from flint import acb_series
    cap=ctx.cap
    ctx.cap=j
    try:
        h=1/acb_series(poly)
    finally:
        ctx.cap=cap
    for i in range(j):
        t=(t+comb(j,i))*w
        tail+=C[j-1,i]*t
        direct+=C[j-1,i]*(w**(i+1)-L*(h[i]+(h[i-1] if i else 0)))
    val=D[j-1,j-1]*tail/(P**j)
    assert val.overlaps(D[j-1,j-1]*(direct-data[4][j-1,0]/P))
    return val


def test(data,H,k,P):
    Y=data[0]
    a,p,V=shapes(data,k)
    b,q,W=shapes(data,k+1)
    X=-H[k]
    Z=W+H[k+1]
    saved=ctx.dps
    ctx.dps=min(saved,120+2*k)
    xx,zz,xz=gram(X,Z,k,Y)
    ctx.dps=saved
    total=a*a*xx+b*b*zz+2*a*b*xz
    assert xx>0 and zz>0 and xx*zz>xz*xz and total>0
    # Positive envelope independent of the cross term.
    first=a*a*xx
    second=b*b*zz
    ratio=total/(first+second)
    assert 0<ratio<2
    pair(data,k)  # Also check both input directions.
    s,t=sq(p),sq(q)
    F=1-q.integral()
    u=k*a*(1-p*(1/s))+(F-(p*F).integral()(1))*(k*(k+1)*b/t)
    direct=(X*a+Z*b)
    check=Poly([direct[k+i]*k*comb(k+i,i) for i in range(k+2)])
    assert all((u(Poly([1,-1]))-check)[i].contains(0) for i in range(k+2))
    weighted=sq(u)*k*k*Y**(2*k)
    pole_size=abs(pole(data,k+1,P))
    assert pole_size>0
    fields=dict(first=first,second=second,actual=total,upper=(first.sqrt()+second.sqrt())**2,
                cosine=xz/(xx*zz).sqrt(),ratio=ratio,gain=total/weighted,
                pole_size=pole_size,combined=pole_size*zz.sqrt(),coef=b,weighted=weighted,
                Hnorm=xx.sqrt(),Znorm=zz.sqrt())
    for name,v in fields.items():
        assert v.rel_accuracy_bits()>65,(name,k,v.str(5))
    return dict(k=k,**{s:float(x) for s,x in fields.items()})


def energy(p,k,Y):
    total=R(0)
    for i in range(1,k+1):
        p=p.derivative()*(R(1)/i)
        total+=sq(p)*(i**4*Y**(2*i))
    return total


def cumulative(data,H,orders):
    Y=data[0]
    P=Poly([1])
    prev=R(0)
    for k in range(1,max(orders)+1):
        r,_,V=shapes(data,k)
        v=V*r
        saved=ctx.dps
        ctx.dps=min(saved,120+2*k)
        size=energy(v,k,Y).sqrt()
        assert size.rel_accuracy_bits()>65 or size.is_zero()
        if k in orders:
            z=(V+H[k])*r
            last=energy(z,k,Y).sqrt()
            Q=energy(P+z,k,Y)
            assert last.rel_accuracy_bits()>65 and Q.rel_accuracy_bits()>65 and (prev+last)**2>Q
            yield dict(k=k,Q=float(Q),prior=float(prev),term=float(size),last=float(last),
                       upper=float(prev+last),fullQ=Q.mid().str(21,radius=False))
        ctx.dps=saved
        prev+=size
        P+=v


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions')
    sums='--sum' in sys.argv
    if sums:
        sys.argv.remove('--sum')
    base=sys.argv[1] if len(sys.argv)>1 else '2'
    n=int(sys.argv[2]) if len(sys.argv)>2 else 194
    if base not in ('2','e') or n<4 or any(not 3<=int(k)<n for k in sys.argv[3:]):
        raise ValueError('Expected base 2 or e, size n >= 4 and orders 3 <= k < n')
    dps=100+n*4
    data=setup(base,n,dps)
    H=corrections(data)
    if sums:
        for result in cumulative(data,H,list(map(int,sys.argv[3:])) or [n-1]):
            print(json.dumps(dict(base=base,**result)),flush=True)
        sys.exit(0)
    L=data[1]
    Y=refine(L,data[0])
    P=acb(Y*(L*Y).cos()/(L*Y).sin(),Y)
    for k in (list(map(int,sys.argv[3:])) or range(3,n)):
        print(json.dumps(dict(base=base,**test(data,H,k,P))),flush=True)
