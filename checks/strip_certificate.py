"""Closed enclosures for a family of welded-strip comparison maps.

NumPy proposes coefficients. All tests use closed balls with python-flint
and the analytic inequalities in docs/General/Strip.md. No interpolation
or numerical optimizer output is accepted without verification.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from functools import lru_cache
from time import perf_counter
import numpy as np
from flint import acb_series, arb as R, acb as C, acb_mat, acb_poly, ctx

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")
ctx.prec = 112
pi = R.pi()
I = C(0, 1)
N, M, NT = 32, 18, 54
S = tuple(1 - (R(10)/19)**k for k in range(1, M+1))
SQ = tuple(v.sqrt() for v in S)


def propose(t):
    x = np.linspace(0.,25.,600)
    p = 1/(1+np.exp(-x))
    q = np.exp(-x)*p
    u,v = t*p,t*q
    g = np.log(np.sin(u)/np.sin(v))
    d = t*p*q*np.sin(t)/(np.sin(u)*np.sin(v))
    D = 2*np.pi-t
    W = 2*np.pi/(D-1j*np.log(t/np.sin(t)))
    b = np.pi/D
    z = lambda y:np.tanh(b*y)+1j/np.cosh(b*y)
    X,Y = z(x),z(g).conj()
    s = 1.-1.9**(-np.arange(1,M+1,dtype=float))
    def mat(Z):
        Z = Z[:,None]
        v = 1-Z*Z
        e = np.arange(N)[None,:]
        h = v/(1-s*(Z*Z))
        return np.concatenate((v*Z**e*np.where(e%2,1j,1),h,1j*Z*h),axis=1)
    A = mat(X)-d[:,None]*mat(Y)
    b = d*(W.real+1j*W.imag*Y) - (W.real+1j*W.imag*X)
    flat = lambda v:np.concatenate((v.real,v.imag))
    return np.linalg.lstsq(flat(A),flat(b),rcond=1.e-13)[0]


WIDE = {27:(2700,2712,343,128),28:(2712,2730,316,192),29:(2730,2740,305,128),
        30:(2740,2747,296,128),31:(2747,2751,291,128),32:(2751,2755,286,128)}

def parameter(k,h):
    if k < 27: return (2*k+1+h)/20
    a,b = WIDE[k][:2]
    return ((a+b)+(b-a)*h)/2000

@lru_cache(None)
def witness(k):
    nc = 10
    v = np.cos(np.pi*(np.arange(nc)+.5)/nc)
    A = np.array([propose(parameter(k,x)) for x in v])
    B = np.polynomial.polynomial.polyfit(v,A,nc-1)
    c = tuple(tuple(R(f"{v:.14f}") for v in row) for row in B.T)
    size = sum(sum(abs(a)*R("2.125")**j for j,a in enumerate(row)) for row in c)
    assert size < 100, (k,size)
    return c


def coef(k,h):
    def value(a):
        r=a[-1]
        for v in a[-2::-1]:
            r=r*h+v
        return r
    return [value(a) for a in witness(k)]


class Map:
    def __init__(self,k,h):
        self.hvar = h
        self.k = k
        self.wide = k > 27
        self.tol = R('.0009') if self.wide else R('.00011')
        self.maxF = R('3.8') if self.wide else R('3.6')
        t = self.t = parameter(k,h)
        D = self.D = 2*pi-t
        self.ell = (t/t.sin()).log()
        self.W = 2*pi/(D-I*self.ell)
        self.b = pi/D
        a = self.a = coef(k,h)
        self.poly = acb_poly([I*v if i%2 else C(v) for i,v in enumerate(a[:N])])
        self.h = a[N:N+M]
        self.j = a[N+M:]

    def fz(self,z):
        zz = z*z
        r = self.poly(z)
        iz = I*z
        for h,j,s in zip(self.h,self.j,S):
            r += (h+iz*j)/(1-zz*s)
        return self.W.real+self.W.imag*iz+(1-zz)*r

    def basic_F(self,z):
        # Group the theta variation before forming the final sum.
        if not hasattr(self,'at_mid'):
            self.at_mid=Map(self.k,self.hvar.mid())
            vals=[]
            for row in witness(self.k):
                v=R(0)
                for j in range(len(row)-1,0,-1):
                    v=v*self.hvar+j*row[j]
                vals.append(v)
            self.dp=acb_poly([I*x if j%2 else C(x) for j,x in enumerate(vals[:N])])
            self.dh,self.dj=vals[N:N+M],vals[N+M:]
        zz=z*z
        r=self.dp(z)
        for h,j,s in zip(self.dh,self.dj,S):
            r += (h+I*z*j)/(1-zz*s)
        g=self.at_mid
        return (g.fz(z)+(1-zz)*r*(self.hvar-self.hvar.mid())+
                (self.W.real-g.W.real)+I*z*(self.W.imag-g.W.imag))

    def defect(self,x):
        q = 1/(1+x.exp())
        p = 1-q
        a,b = (self.t*p).sin(),(self.t*q).sin()
        g = (a/b).log()
        d = self.t*p*q*self.t.sin()/(a*b)
        u,v = self.b*x,self.b*g
        return self.fz(C(u.tanh(),1/u.cosh())) - d*self.fz(C(v.tanh(),-1/v.cosh()))

    def F(self,u):
        z = ((u-I*(pi+self.t/2))*self.b/2).tanh()
        return self.fz(z)

    def primitive(self,u):
        x = (u-I*(pi+self.t/2))*self.b/2
        z = x.tanh()
        q = self.ipoly(z)
        zz = z*z
        for h,j,s,r in zip(self.h,self.j,S,SQ):
            q += (h/r)*(z*r).atanh()-I*j*(1-s*zz).log()/(2*s)
        return self.W.real*u+(I*self.W.imag*x.cosh().log()+q)*2/self.b

    def prepare(self):
        self.ipoly = self.poly.integral()
        self.origin = self.primitive(I*pi)
        self.H = pi-2*(self.t.sin()/((-self.t/self.t.tan()).exp()-self.t.cos())).atan()
        self.T = (pi+self.height(I*self.H))/2
        self.cap = (pi+self.H)/2-self.t
        self.A = 1-self.t/self.t.tan()
        self.M = R(".595") if self.wide else R(".56") if self.k==27 else R("0.55") if self.k>=25 else R("0.42") if self.k>=22 else R(".28")
        self.cut = R(WIDE[self.k][2])/100 if self.k>=27 else R("7.5") if self.k<22 else R("6.25") if self.k<25 else R("4.95") if self.k==25 else R("4.25") if self.t.mid()<R("2.65") else R("3.6")

    def prepare_short(self):
        ctx.cap = 17
        v = acb_series([-I*self.t/2,1])*(I*self.b/2)
        z = v.tan()/I
        zz = z*z
        r = self.poly[N-1]
        for j in range(N-2,-1,-1):
            r = z*r+self.poly[j]
        for h,j,s in zip(self.h,self.j,S):
            r += (z*(I*j)+h)/(1-zz*s)
        A = (z*(self.W.imag*I)+self.W.real+(1-zz)*r).integral()
        assert A.prec >= 17
        self.local = acb_poly([A[j] for j in range(17)])

    def height(self,u):
        v = u-I*pi
        a = v.abs_upper()
        err = a*self.tol
        if a<(pi-self.t)*R(".56"):
            if not hasattr(self,"local"):
                self.prepare_short()
            q = a/(pi-self.t)
            err += self.maxF*a*q**16/(17*(1-q))
            return pi+self.local(v).imag+R(0,err)
        u0 = u.mid()
        if not abs((u0.imag-pi-self.t/2)*self.b/2)<pi/2:
            return R("nan")
        return pi+(self.primitive(u0)-self.origin).imag+(self.F(u)*(u-u0)).imag+R(0,err)

    def g(self,u):
        p = 1/(1+(-u).exp())
        q = (-u).exp()*p
        return ((self.t*p).sin()/(self.t*q).sin()).log()

    def bounds(self):
        a = [v.abs_upper() for v in self.a]
        mass = sum(a[:N])+sum((x+y)/(1-s) for x,y,s in zip(a[N:N+M],a[N+M:],S))
        slope = abs(self.W.imag)+sum((2+2*j)*v for j,v in enumerate(a[:N]))
        slope += sum((2*x+4*y)/(1-s) for x,y,s in zip(a[N:N+M],a[N+M:],S))
        return mass,slope


def matrices():
    a = [pi*(2*i+1)/(2*NT) for i in range(NT)]
    X = [v.cos() for v in a]
    A = acb_mat([[((2 if j else 1)*((j*v).cos()))/NT for v in a] for j in range(NT)])
    L = acb_mat([[k*(1 if j==0 else 2) if j<k and (k-j)%2 else 0 for k in range(NT)] for j in range(NT)])
    return X,A,A.transpose(),(L*A).transpose()


def defects(k):
    nodes,A,B,B1 = matrices()
    maps = [Map(k,x) for x in nodes]
    bound = R(0)
    grad = R(0)
    area = R(0)
    darea = R(0)
    for i in range(40):
        x = [(2*i+1+u)*5/16 for u in nodes]
        E = acb_mat([[f.defect(t) for t in x] for f in maps])
        Z = A*E
        # Coefficients of the interpolant, then its derivative on [-1,1].
        a = sum(d.abs_upper() for d in (Z*B).entries())+R("1e-12")
        b = sum(d.abs_upper() for d in (Z*B1).entries())*16/5+R("1e-10")
        bound = bound.max(a)
        grad = grad.max(b)
        area += a*5/4
        darea += b*5/4
    if k>27:
        assert bound<R("7.2e-6") and grad<R(".000112"), (k,bound,grad)
        assert area<R("5.5e-5") and darea<R(".00062"), (k,area,darea)
        return bound,grad,area,darea
    assert bound<R("1.66e-6") and grad<R("2.4e-5")
    assert area<R("1.3e-5") and darea<R(".000155")
    return bound,grad,area,darea


def panel(k,i,n):
    return Map(k,R(2*i+1-n,1)/n)


def check_basic(f):
    m,dr = f.bounds()
    assert (m<9 and dr < 36) if f.wide else (m < 3 and dr < 13)
    tau = 2*dr*((-25*f.b).exp()+((-25+f.ell)*f.b).exp())
    assert tau+R("2e-9") < R("0.00000046"), (f.t,dr,tau)
    bnd = []
    for up in [1,-1]:
        stack = [(R(0),pi/2)]
        count = 0
        while stack:
            l,h = stack.pop()
            count += 1
            eta = (l+h)/2+R(0,(h-l)/2)
            c,s = eta.cos(),eta.sin()
            z = C(c,up*s)
            if h < (R(".00003") if f.wide else R(".0001")):
                F = f.W+ C(R(0,dr*h),R(0,dr*h))
            else:
                F = f.basic_F(z) if f.wide else f.fz(z)
            ok = F.real > R("1.002") and abs(F) < (R("1.78") if up==1 else f.maxF) and abs(F.imag) < (f.M-(R(".0018") if f.wide else R(".0003")))*F.real
            if not ok:
                if h-l < R("0.0000001"):
                    raise ValueError((f.k,f.t,l,up,F,f.M))
                stack.extend([(l,(l+h)/2),((l+h)/2,h)])
        bnd.append(count)
    return bnd


def strip_tail(f, cut, extra, norm=R("1.74")):
    # The two horizontal rays and the closing vertical side suffice.
    rho = (-f.b*cut).exp()
    counts = 0
    for side in (-1,0,1):
        jobs = [(R(0),R(1))] if side else [(R(-1),R(1))]
        while jobs:
            a,b = jobs.pop()
            counts += 1
            if side and b*rho < (R(".000017") if f.wide else R(".00005")):
                v=f.W+C(R(0,R(".0013")),R(0,R(".0013")))
            else:
                w=(a+b)/2+R(0,(b-a)/2)
                e = rho*(I*side*w if side else (I*(pi/2*w)).exp())
                z = 1-2*e/(1+e)
                v = f.fz(z)
            if v.real>R("1.21") and abs(v)<norm and v.real+extra < (R("1.4989") if f.wide else R("1.4998")):
                continue
            if b-a < R("0.00000001"):
                raise ValueError(("tail",f.k,f.t,cut,extra,a,side,v))
            jobs.extend([(a,(a+b)/2),((a+b)/2,b)])
    return counts


def check_far(f):
    r,ell,A = f.cut,f.ell,f.A
    if f.wide:
        h = ell-R(".08")
        z = lambda x:A/(x.exp()-2)
        P = lambda x:-(1-z(x)).log()
        assert z(R("2.76"))<R(".57") and P(R("2.76"))<ell
        assert P(r+h)<R(".08")
        E = (z(r+h)/(1-(-h).exp())).expm1()
        assert E<R(".09")
        return strip_tail(f,r,R(0))+strip_tail(f,r+h,R("1.581")*E,R("1.58"))
    h = ell-R(".06")
    p = lambda x:A/(x.exp()-A-2)
    assert h>0 and p(R("2.9"))<ell and p(r+ell-p(r))<R(".06")
    E = (p(r+h)/(1-(-h).exp())).expm1()
    assert E<R(".05")
    if f.k<22:
        assert r-ell-p(r)>R("6.25")
        return strip_tail(f,R("6.25"),R("1.75")*E.max(p(r)))
    if r > 4:
        return strip_tail(f,r,R("1.75")*E)
    return strip_tail(f,r,R(0))+strip_tail(f,r+h,R("1.75")*E)


def inverse_cap(f):
    t = f.t
    c = (pi-f.H)/2
    assert c > 0 and 0 < f.cap < R(".86")
    assert (t.sin()/((t*(t/2).tan()).exp()-t.cos())).atan()*2 < c
    # v=x+i(pi-t-c). Avoid cancellation at the logarithmic tip.
    jobs = [(R(0),R(3))]
    count = 0
    while jobs:
        l,r = jobs.pop()
        x = (r+l)/2+R(0,(r-l)/2)
        count += 1
        q0 = -(-x+I*c).exp()
        z = q0*(I*t).exp()
        b = 1+q0
        a = 1+q0*(2*I*t).exp()
        B = (a.log()-b.log())/(2*I)
        d = z*t.sin()/(a*b)
        angle = d.arg()-(t-B).arg()-B.arg()
        if abs(angle)<(R('1.03') if f.wide else R(1)):
            continue
        if r-l < R("0.0000001"):
            raise ValueError(("inverse",t,l,angle))
        jobs.extend([(l,(r+l)/2),((r+l)/2,r)])
    return count


def check_heights(f):
    # Signs separating the central, one-shift and asymptotic cases.
    t,r,T,M = f.t,f.cut,f.T,f.M
    assert 0<T<pi and 0<f.height(I*t)<T
    if f.wide:
        assert f.height(C(R("1.14"),t))<T
        assert f.height(C(R("2.76"),2*pi))<T+2*pi
        assert f.height(f.g(C(R("1.14"),R("1.27")))+I*t)>T
        assert f.height(C((r+f.ell+R(".08")).upper(),t))<T+pi
        assert f.height(C(r,2*pi))>T+2*pi
        for x in [R("2.76"),R("4.16")]:
            error=-(1-f.A/(x.exp()-2)).log()
            loss=error+M*(f.ell+error)
            assert t>loss and (x<4 or t-loss>R("1.27"))
        assert f.ell<2 and f.A<R("7.8") and 1<f.W.real<R("1.5")
        return True
    assert f.height(C(R("1.36"),t))<T
    assert f.height(C(R("2.9"),2*pi))<T+2*pi
    assert f.height(f.g(C(R("1.36"),R("1.27")))+I*t)>T
    assert f.height(C((r+f.ell+R(".06")).upper(),t))<T+pi
    if f.k>=22:
        assert f.height(C(r,2*pi))>T+2*pi
    for x in [R("2.9"),R("4.3")]:
        error = f.A/(x.exp()-f.A-2)
        loss = error+M*(f.ell+error)
        assert error<R(".8") and t>loss
        if x>4:
            assert t-loss>R("1.27")
    assert t-M*R("1.4")>R("1.27")
    assert f.ell<R("1.88")
    d = 1-t/(2*pi)
    nu = 2*pi*t/(t*t+f.ell*f.ell)
    if f.k<27: assert nu-1>d
    assert f.W.real<R("1.5")
    return True


def propose_height(f):
    import cmath
    # Approximate starting values. The interval residual below proves the
    # enclosure even if the numerical root finder does not converge.
    p,theta,W,b = np.pi,float(f.t.mid()),complex(f.W.mid()),float(f.b.mid())
    a = list(map(lambda v:float(v.mid()),f.a))
    powers = [(1j if i%2 else 1)*u for i,u in enumerate(a[:N])]
    rationals = [(float(r.mid()),float(s.mid()),h,j) for r,s,h,j in zip(SQ,S,a[N:N+M],a[N+M:])]
    def val(y,v):
        x = (y+1j*(v-p-theta/2))*b/2
        z = cmath.tanh(x)
        zz = z*z
        z0,der,q = 1,0,0
        for j,c in enumerate(powers):
            der += c*z0
            z0 *= z
            q += z0*(c/(j+1))
        for r,s,h,j in rationals:
            der += (h+1j*z*j)/(1-s*zz)
            q += (h/r)*cmath.atanh(z*r)-1j*j*cmath.log(1-s*zz)/(2*s)
        height = W.real*v+(W.imag*cmath.log(cmath.cosh(x)).real+q.imag)*2/b
        slope = W.real-W.imag*z.imag+((1-zz)*der).real
        return height,slope
    target = val(0,p)[0]+float(f.T.mid())
    def calc(y):
        v = p+(float(f.T.mid())-y*W.imag)/W.real
        for _ in range(5):
            H,A = val(y,v)
            v = min(2*p,max(theta,v+(target-H)/A))
        return R(float(v))
    return calc


def s_one(f,y):
    if not hasattr(f,"proposal"):
        f.proposal = propose_height(f)
    v = f.proposal(float(y.mid()))
    # The vertical derivative is between 1 and 3.61. Clamp the test
    # height to the basic strip when the root lies by the lower seam.
    if not f.t < v:
        v = f.t.upper()
    assert v < 2*pi
    D = f.T+pi-f.height(C(y.mid(),v))
    return v+D*(R(".63",".37") if f.wide else R(".64",".37"))+R(0,f.M*y.rad())


def shift_mid(t,z):
    q = (-z).exp()
    p = 1/(1+q)
    if z.real > R("2.88"):
        return z+I*t+((t*p).sin()*q/(t*q*p).sin()).log()
    return I*t + ((t*p).sin()/(t*q*p).sin()).log()


def step(f,z):
    # Mean value enclosure in the input and in theta. Every segment
    # stays either in the principal strip or in the right half-plane.
    t = f.t
    q = (-z).exp()
    p = 1/(1+q)
    q = q*p if z.real>1 else 1-p
    a,b=t*p,t*q
    u,v=a.sin(),b.sin()
    gz = t*p*q*t.sin()/(u*v)
    gt = I+p*a.cos()/u-q*b.cos()/v
    return shift_mid(t.mid(),z.mid())+gz*(z-z.mid())+gt*(t-t.mid())


def step_center(f,z):
    # Phi near the imaginary axis with the common limiting term removed.
    t=f.t
    q = (-z).exp()
    p = 1/(1+q)
    v = (-z.mid()).exp()
    a0=2*I*t.mid()/(1+v)
    E = a0+(2*I*p)*(t-t.mid())+2*I*t*q*p*p*(z-z.mid())
    Q = E.exp()
    w = (-2*I*t).exp()
    return I*pi + (1+Q*(w-1)/(1-Q*w)).log()


def angle_at(f,z):
    t=f.t
    q=(-z).exp()
    p=1/(1+q)
    q=q*p if z.real>1 else 1-p
    a,b = (t*p).cot(),(t*q).cot()
    u=z.mid()
    s=t.mid()
    r=(-u).exp()
    v=1/(1+r)
    d=s*r*v*v*s.sin()/((s*v).sin()*(s*r*v).sin())
    return d.arg()+((1-2*p-t*p*q*(a-b))*(z-u)-(p*a+q*b)*(t-s)).imag


def center_box(f,y):
    s = s_one(f,y)
    u = C(y,s-2*pi)
    if not u.is_finite():
        return "s",u
    if f.wide and y.mid()<R("2.76"):
        z = angle_at(f,u)
        if not (-pi<u.imag<0 and abs(z)<R("1.25")):
            return "arg",u,z
        der=f.F(C(y,s))+C(R(0,f.tol),R(0,f.tol))
        if not (der.real>0 and der.arg()-z < R("1.567")):
            return "joint",u,z,der
    elif not f.wide and y.mid() < R("2.9"):
        z = angle_at(f,u)
        if not (-pi<u.imag<0 and abs(z)<R("1.058")):
            return "arg",u,z
    # Confirm the logarithm chart for the whole segment to the midpoint.
    if not (u.real>R("2.88") or abs(u.imag)<pi):
        return "chart",u
    w = step(f,u)
    if not w.is_finite():
        return "shift",u,w
    if w.imag.upper()>=0:
        if not (w.imag<pi and abs(w.imag.mid())<pi):
            return "B",u,w
        h = step_center(f,w) if y.mid()<R("2.6") else step(f,w)
        if not h.is_finite():
            return "second",u,h
        gap = f.T-f.height(h)
        if not gap>0:
            return "middle",s,w,h,gap
    if w.imag.lower()<=0:
        gap = f.T+2*pi-f.height(w+2*I*pi)
        if not gap>0:
            return "upper",s,w,gap
    return None


def center(f,min_step=R("0.0001")):
    edge = f.cut+f.ell+(R(".08") if f.wide else R(".06"))
    middle=R("2.76") if f.wide else R("2.9")
    jobs = [(R(0),middle),(middle,edge.upper())]
    count = 0
    while jobs:
        l,r=jobs.pop()
        count += 1
        y=(r+l)/2+R(0,(r-l)/2)
        q=center_box(f,y)
        if q is None:
            continue
        if r-l < min_step:
            return (l,q,count)
        jobs.extend([((l+r)/2,r),(l,(l+r)/2)])
    return count

def block(k):
    start = perf_counter()
    errors = defects(k)
    n = WIDE[k][3] if k >= 27 else 256 if k == 26 else 32
    total = 0
    for i in range(n):
        f = panel(k,i,n)
        f.prepare()
        check_basic(f)
        check_far(f)
        inverse_cap(f)
        check_heights(f)
        num = center(f)
        assert isinstance(num,int), (k,i,n,f.t,num)
        total += num
    return k,n,total,tuple(float(u) for u in errors),perf_counter()-start


def run(jobs=1, bits=112):
    import multiprocessing
    assert jobs>=1 and bits>=100
    if jobs==1:
        init_precision(bits)
        rows = list(map(block,range(17,33)))
    else:
        with multiprocessing.Pool(jobs, initializer=init_precision, initargs=(bits,)) as pool:
            rows = pool.map(block,range(17,33),chunksize=1)
    for k,n,c,errors,seconds in rows:
        label = f"{k}/10 to {k+1}/10" if k < 27 else f"{WIDE[k][0]}/1000 to {WIDE[k][1]}/1000"
        print(f"{label}   panels {n}   tested {c}   {seconds:.2f}s   max, slope, integrals",
              " ".join(f"{e:.4g}" for e in errors))
    a,b = R("2.71"),R("2.712")
    def sign(t):
        return 2*pi*t/(t*t+(t/t.sin()).log()**2)-2+t/(2*pi)
    assert sign(a)>0 and sign(b)<0
    for _ in range(80):
        m = (a+b)/2
        if sign(m)>0:
            a=m
        else:
            assert sign(m)<0
            b=m
    t = a.union(b)
    L = (t/t.sin())*(-t/t.tan()).exp()
    assert 2400<L<2425
    print(bits, "bits. Passed.", sum(row[1] for row in rows), "panels.",
          sum(row[2] for row in rows), "tested boxes (including parents).")
    print("Original weight boundary. Angle =",t.str(22),"log base =",L.str(20),"base =",L.exp().str(14))
    a,b=R("2.754"),R("2.755")
    def gap(t):
        return 2*pi*t/(t*t+(t/t.sin()).log()**2)-R("1.5")
    assert gap(a)>0 and gap(b)<0
    for _ in range(80):
        m=(a+b)/2
        if gap(m)>0:
            a=m
        else:
            assert gap(m)<0
            b=m
    t=a.union(b)
    L=(t/t.sin())*(-t/t.tan()).exp()
    assert 6285<L<6286
    print("Trace weight boundary. Angle =",t.str(22),"log base =",L.str(20),"base =",L.exp().str(14))


def init_precision(bits):
    global pi,S,SQ
    ctx.prec = bits
    pi = R.pi()
    S = tuple(1-(R(10)/19)**k for k in range(1,M+1))
    SQ = tuple(v.sqrt() for v in S)
    witness.cache_clear()


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--bits",type=int,default=112)
    a = p.parse_args()
    run(a.jobs,a.bits)
