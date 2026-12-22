from density_process import ensemble, R, Mat
from flint import ctx
import sys,json

def check(n,base):
    ctx.dps=5*n+80
    L=R(1) if base=='e' else R(2).log()
    E=ensemble(n,L,0)
    Z=E.det()
    V=Mat(n,n)
    N=Mat(n,n)
    f=R(1)
    for i in range(n):
        if i:
            f*=L/(i+1)
            N[i,i-1]=n*L/(i+1)
        for h in range(n):
            V[i,h]=int(i==h)+f*(n-h)*h**i
    C=V-N
    assert C.det().overlaps(Z)
    invC=C.inv()
    K=-(invC*N)
    # A power with row sums below one certifies the disk |z-1| <= 1.
    P=K
    certified=0
    for j in range(13):
        if all(sum(abs(x) for x in row)<1 for row in P.tolist()):
            certified=2**j
            break
        if j<12:P=P*P
    print('power test',base,n,certified,flush=True)
    def tr(m):return sum(m[i,i] for i in range(n))
    mu=tr(K)
    var=mu-tr(K*K)
    A=E.inv()
    weights=[(1+1/R(n-h)).log() for h in range(n)]
    B=Mat([[weights[i]*A[i,h] for h in range(n)] for i in range(n)])
    vlog=sum(weights[i]**2*A[i,i] for i in range(n))-tr(B*B)
    # Column scaling: det(I-zN+(V-I)diag(exp(w t))).
    U=invC*(V-Mat([[int(i==j) for j in range(n)] for i in range(n)]))
    KU=K*U
    cov=-sum(weights[i]*KU[i,i] for i in range(n))
    ell=(1+1/R(n)).log()
    logtotal=vlog+2*cov*ell+ell**2*var
    assert (U+A)[0,0].contains(1)
    assert 0<var<n and 0<logtotal and 0<vlog
    # Independent check by evaluating the two generating polynomials.
    for x in (R(2)/3,R(5)/4):
        w=[R(n-h)/(n*x-h) for h in range(n)] if n%3 or x>1 else None
        if w is not None:
            assert (V-x*N).det().overlaps(ensemble(n,L,n*(x-1),w).det())
    if n<=8:
        first=second=R(0)
        from flint import arb_poly as Poly
        # Independently reconstruct the distribution of the exponent d
        M=Mat([[R(h)**i if i else R(1) for i in range(n+1)] for h in range(n+1)]).inv()
        Elist=[ensemble(n,L,h-n) for h in range(n+1)]
        for mask in range(1<<n):
            S=[i for i in range(n) if mask>>i&1]
            if not S: continue
            p=Poly((M*Mat([[Mat([[a[i,j]-int(i==j) for j in S] for i in S]).det()] for a in Elist])).entries())
            mul=1
            for h in S:
                p,rem=divmod(p,Poly([-h,1]))
                assert rem[0].contains(0)
                mul*=n-h
            for d,c in enumerate(p.coeffs()):
                first+=mul*c*n**d*d
                second+=mul*c*n**d*d*d
        assert (first/Z).overlaps(mu) and (second/Z).overlaps(var+mu*mu)
    fields=dict(mu=mu,var=var,var_over_n=var/n,vlog=vlog*n**2,cov=n*cov,total=logtotal*n**2)
    for value in fields.values():assert value.rel_accuracy_bits()>50
    print(json.dumps(dict(base=base,n=n,power=certified,**{k:float(x) for k,x in fields.items()})),flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    for n in map(int,sys.argv[1:]):
        for base in ['e','2']:check(n,base)
