"""Validated bounds for docs/WeldingGeometry.md. Only python-flint is needed.
python -B checks/welding_geometry.py
The coefficients are candidate rational data. Every required property of them is checked.
"""
from flint import acb as C, acb_poly as Poly, arb as R, ctx
from time import perf_counter
if not __debug__:
    raise RuntimeError('Do not turn off assertions')
ctx.prec=128
pi=R.pi()
I=C(0,1)
DATA={
'e':[-187933921,-801035921,120688453,-206458259,16335949,-92870906,4296369,-49157422,1081203,-29531673,130506,-19357990,-181630,-13516764,-278532,-9937573,-300309,-7605706,-293764,-6058964,-281808,-4997171,-271233,-4317948,-273102,-3948530,-304686,-4089297,-438406,-6071039],
'2':[-71615998,-573880956,51329560,-142974895,5757024,-59502842,1054460,-30459461,64334,-17870570,-164917,-11507483,-208612,-7919664,-201294,-5750990,-182253,-4353216,-162167,-3433188,-145958,-2804319,-134185,-2400699,-130069,-2173810,-140120,-2223285,-202811,-3314496]
}
def select(base):
    global th,L,m,Y,D,ell,beta,ph,pu,pv,pa,dp,ddp,M,er
    L=R(1) if base=='e' else R(2).log()
    th=R('1.337' if base=='e' else '1.086')
    def fn(x):return (x/(L*x.sin())).log()-x*x.cos()/x.sin()
    for _ in range(6):
        th=(th-fn(th)*th/((1-th*th.cos()/th.sin())**2+th*th)).mid()
    lo,hi=th-R('1e-30'),th+R('1e-30')
    assert 0<lo<hi<pi/2 and fn(lo)<0<fn(hi)
    th=lo.union(hi)
    ell=(th/th.sin()).log()
    Y=th/L
    m=(ell-L.log())/L
    D=2*pi-th
    beta=(D+I*ell)/(2*pi)
    assert R('1.08')<th<R('1.338') and ell<R('0.319') and ell>R('0.205')
    assert 1<Y<R('1.57') and 0<m<1 and R('0.78')<beta.real<R('0.84')
    assert 1/th.sin()**2-1/th**2<R('0.52')
    assert th**2*R('0.52')<2 and th**2*R('0.52')/(6*R(3).sqrt())<R('0.091')
    gmin=(th/2)/(th/2).tan()
    assert gmin>R('0.84') and -gmin.log()<R('0.17') and 2*ell/R('0.84')<R('0.76')
    c=[0,0]+[R(v)/10**11*(1 if j%2==0 else I) for j,v in enumerate(DATA[base],2)]
    c0=-(beta.conjugate().log())-sum(c)
    c[0],c[1]=C(c0.real),I*c0.imag
    M=sum(j*abs(z) for j,z in enumerate(c))
    S=sum(abs(z) for z in c[1:])
    assert M<R('0.16') and M<2*c0.imag and c0.imag/2-(S-c0.imag)>R('0.007')
    ph=Poly(c)
    dp=ph.derivative()
    ddp=dp.derivative()
    pu=pi/(2*D)
    pv=I*(pi+th/2)
    pa=2*pu
    er=R('0.002')
    assert pa>R('0.60') and pa<R('0.64')
    assert R('0.5')*R('0.0005')+R('1.35')*R('0.004')/(4*pi)+pi*R('0.002')/(6*R('0.98')) < er
    arg=R('0.095' if base=='e' else '0.061')
    assert (S+er)<arg
    assert arg.tan()<R('0.097' if base=='e' else '0.062')
    assert (c0.real-S-er).exp()*arg.cos()>R('1.12')
    assert (c0.real+S+er).exp()<R('1.41')
    assert R('1.41')*(er.exp()-1)<R('0.0029')
    assert R('1.41')*er.tan()<R('0.003')
    print('base',base,'theta',th.str(12),'beta',beta.str(10),flush=True)

def seam(t):
    a=pa*t
    return C(a.tanh(),1/a.cosh())
def glue(t):
    x=(-t).exp()
    p,q=1/(1+x),x/(1+x)
    b,c=th*p,th*q
    ratio=b.sin()/c.sin()
    u=ratio.log()
    d=th*p*q*th.sin()/(b.sin()*c.sin())
    return u,d,q-p-th*p*q*(1/b.tan()-1/c.tan()),ratio
def residual(t):
    u,d,_,_=glue(t)
    return ph(seam(t))-ph(seam(u).conjugate())-d.log()
def dr(t):
    u,d,e,_=glue(t)
    x,y=seam(t),seam(u).conjugate()
    return pu*(dp(x)*(1-x*x)-dp(y)*(1-y*y)*d)-e
def fit_check():
    # Each panel uses the interval derivative and the center value.
    t0=16
    tail=(-R('0.60')*t0).exp()
    assert 2*M*(1+(pa*ell).exp())+2*(-R('0.40')*t0).exp()<1
    assert 2*M*pa*(1+(pa*ell).exp())+2*(-R('0.40')*t0).exp()<2
    total=2*tail/R('0.60')
    assert tail<R('0.0005') and 2*tail<R('0.002')
    def panel(t,r):
        e=abs(dr(R(t,r)))
        z=abs(residual(t))+e*r
        if e<R('0.002') and z<R('0.0005'):
            return 4*r*z
        assert r>R('1e-6'),(t,r,e,z)
        return panel(t-r/2,r/2)+panel(t+r/2,r/2)
    N=256
    r=R(1)/(2*N)
    for j in range(t0*N):
        total+=panel((2*j+1)*r,r)
    assert total<R('0.004'),total
    print('residual L1 bound',total.upper().str(7),flush=True)

def symmetric(x):
    return (-x).union(x)

def integralV(a,b):
    # Integral of the approximate derivative on an imaginary axis segment.
    h=(b-a)/1024
    s=R(0)
    for j in range(1024):
        t=a+(j+R('0.5'))*h+symmetric(h/2)
        value=ph(((I*t-pv)*pu).tanh()).exp()
        assert value.imag.contains(0)
        s+=value.real
    return s*h+symmetric((b-a)*R('0.0029'))

def small(x):return R(str(x))

def core(base):
    global T,d0,cap,b,hb,Tm,Tp,amx,dh
    T=integralV(pi,pi+2*th)/2
    hb=pi-integralV(th,pi)
    b=pi+T
    d0=ph(((I*pi-pv)*pu).tanh()).exp().real+symmetric(R('0.0029'))
    cap=Y*d0/T.sin()
    Tm,Tp,amx,dh=(map(small,('1.662','1.671','0.097','0.75')) if base=='e'
        else map(small,('1.298','1.306','0.062','0.60')))
    assert Tm<T<Tp and pi-T>R('1.46')
    assert R('0.738' if base=='e' else '0.581')<hb<dh
    assert d0>R('1.286' if base=='e' else '1.215')
    assert abs(1/T.tan())<R('0.30') and cap>R('1.72' if base=='e' else '1.96')
    assert Tm>R('0.625') and pi-Tp>R('0.625')
    assert dh+amx*R('8.5')<Tm
    assert (R('0.60')).tanh()>R('0.50')
    print('T, hb, d0, cap intervals:',T.str(7),hb.str(7),d0.str(7),cap.str(7),flush=True)

def path(base):
    # Approximation on -5 <= t <= 0. A disk of radius 1.75 stays in the strip.
    for j in range(5*128):
        t=R(-(2*j+1),1)/256
        x=((t+I*pi-pv)*pu).tanh()
        d=pu*(1-x*x)
        p=ph(x).exp()
        u=dp(x)*d
        v=ddp(x)*d*d-2*pu*x*u
        assert abs(p*u)+R('0.0029')/R('1.75')<R('0.05'),(t,p*u)
        assert abs(p*(u*u+v))+2*R('0.0029')/R('1.75')**2<R('0.030'),(t,p*(u*u+v))
    assert pi-th>R('1.75')
    # Error bounds for the csch^2 comparison
    loss=8*R('0.005')/d0+4*(R('0.025')*R('0.3')+25*R('0.025')**2/2+(R('0.025')/d0)**2)
    margin=d0*d0/T.sin()**2-1-(m.max(1-m)/Y)**2-(d0*d0-1)/3-loss
    assert 1-25*(loss/4)>0 and margin>R('0.02'),(loss,margin)
    print('path squared margin / Y² >=',margin.lower().str(8),flush=True)

def tails():
    # For |z|=|exp(-u)|<=1/20, q=z/(1+z).
    # F=log sinc.  |F'(u)| <= r / (3(1-r^2/pi^2)), |u|<=r.
    a=R(1)/20
    r=th/(1-a)
    c=r/(3*(1-r*r/pi**2))
    c0=r*a/(3*(1-(r*a/pi)**2))
    h=th*(c+c0)/(1-a)
    assert (-R(3)).exp()<a and h*(h*a).exp()<2
    # Hence |g'(u)-1|, |g(u)-u+ell| < 2 exp(-t).
    edge=2*(-R(3)).exp()
    assert edge+ell<R('0.42') and edge<ell
    assert 1-edge>R('0.73') and R('2.43')+edge<pi
    # |x|>8.5 and n periods below the initial graph.
    x=R('8.5')
    q=R('1.5')+R('0.016')*x
    assert (dh+pi-Tm)/(2*pi)+1<R('1.5') and amx/(2*pi)<R('0.016')
    a=x/R('1.41')-R('0.42')*q
    assert a>R('5.3') and (2*q*(-a).exp()).exp()-1<R('0.02')
    assert R(1)/R('1.41')-R('0.42')*R('0.016')>R('0.69')
    assert q*R('0.69')>R('0.016')
    # If |t|>=5.5, 1/sigma' is chi' times a factor close to 1.
    z=2*(-R('4.8')).exp()
    assert z/(1-z)<R('0.021') and R('0.02')/R('0.98')<R('0.021')
    assert R('1.12')-R('1.41')*R('0.021')>R('1.07')
    assert R('1.41')*R('1.021')<R('1.48')
    eps=R('0.021')*(1+amx*amx).sqrt()
    assert eps<1 and (amx+eps)/(1-eps)<R('0.13')
    assert pi/R('1.48')*3>2*pi and 2*pi/R('1.07')<2*pi
    assert R('1.41')*R(6)<x and R(6)-R('0.42')>R('5.5')

def grid(check,x0,x1,y0,y1,level=0):
    # Adaptive rectangular cover. Small enlargement from Arb radii is outward.
    x=(x0+x1)/2
    y=(y0+y1)/2
    if check(C(x0.union(x1),y0.union(y1))):
        return 1
    assert level<21,(x,y)
    return sum(grid(check,a,b,c,d,level+1) for a,b in ((x0,x),(x,x1)) for c,d in ((y0,y),(y,y1)))

def inverse_check(base):
    global lo1,hi1
    tails()
    assert (Tp-hb+R('0.005'))/R('1.12')<R('0.84' if base=='e' else '0.66')<R('0.73')*th
    assert (pi+dh+amx*R('1.41')*3-Tm)/R('1.12')<R('2.43')
    assert (pi+dh+amx*R('8.5')-Tm)/R('1.12')<R('2.81')
    assert R('1.8')*amx<R('0.23')
    def check(u):
        s,d,_,w=glue(u)
        return ((w.real>0 or not w.imag.contains(0)) and d.real>R('0.23') and abs(d.imag)<R('1.8') and
            abs((s-u).real)<R('0.7') and abs(s.imag)<pi and
            (u.imag>th or (d.real>R('0.73') and abs(d.imag)<1)))
    np=grid(check,R(0),R(3),R(0),R('2.43'))
    lo1,hi1=map(small,('-1.85','-1.80') if base=='e' else ('-2.10','-2.03'))
    assert -pi<lo1 and 2*pi+lo1>pi
    assert pi+integralV(pi,2*pi+lo1)<b<pi+integralV(pi,2*pi+hi1)
    print('g and inverse, rectangle count',np,flush=True)

def overlap(base):
    # Bound the image of the translated left arc, 0<=t1<=4.
    assert R('8.5')/R('1.12')<R('7.6')
    assert th+R('0.84')<pi and hi1+R('0.003')*R('7.6')<0
    assert -lo1+4*amx<R('2.43')
    r=R(0)
    h=R('0.003')
    smax=hi1+h*R('5.5')
    # Check only rectangles meeting lo1-amx*t <= s <= hi1+.003*t
    def check(u):
        if u.imag<lo1-amx*u.real or u.imag>hi1+h*u.real:
            return True
        z,_,_,_=glue(u)
        a=z.imag+th
        p=((m-I*Y*(u/2).tanh())*L).exp()
        return (a>smax+R('0.07') and a<-R('0.03') and
                abs(p)<cap-R('0.03') and abs(p-1)<cap-R('0.03'))
    ng=grid(check,r,R(4),lo1-amx*4,hi1+h*4)
    t=R('7.6')
    assert lo1-amx*t+th-2*(-R(4)).exp()>smax+R('0.07')
    assert hi1+h*t+th+2*(-R(4)).exp()<-R('0.03')
    # At t1>=4, |t|>=3.58. Also covers |t|>=5.5 and the path tail.
    pmax=(Y*Y+m.max(1-m)**2).sqrt()
    assert pmax+2*Y/(R('3.58').exp()-1)+R('0.03')<cap
    print('overlap, rectangle count',ng,flush=True)

def constants(base):
    # Fixed point, derivative bounds, and the Fourier symbol.
    h0=-abs(beta).log()
    assert R('0.18')<h0<R('0.24')
    lin=R('1.35')*R('0.76')/(4*pi)
    re=lin*R('0.15').sin()+R('0.15').tan()*R('0.34')/(2*pi)
    im=lin+pi*R('0.091')/(6*R('0.98'))
    assert h0-re-R('0.17')/2>R('0.07') and h0+re<R('0.261')<R('1.35').log()
    assert im<R('0.131') and R('0.15').cos()>R('0.98')
    assert lin+R('1.35')*R('0.34')/(2*pi*R('0.98'))<R('0.16')
    la=C(ell,th)
    nu=2*pi*th/abs(la)**2
    Delta=la/beta
    a0,delta=Delta.real,Delta.imag
    assert nu>4 and R('0.295')<a0<R('0.52') and R('1.28')<delta<R('1.68')
    # Inside the disk, the end exponent loses one from the original exponent.
    assert ((2*pi*I/Delta).real-(nu-1)).contains(0)
    exponent = 2*(nu-1)
    target = R('9.16828' if base=='2' else '6.89390')
    assert abs(exponent-target)<R('0.000005')
    assert exponent>R('9.16' if base=='2' else '6.89')
    # Tail shifts and margins for the identification lemma
    assert pi*3/R('1.48')-2*pi>R('0.08') and 2*pi-pi/R('1.07')>R('3.3')
    assert 2*(-R('5.5')).exp()<R('0.01')
    assert R('0.19')<ell-R('0.01') and ell+R('0.01')<R('0.33')
    assert th-R('0.01')-R('0.13')*R('0.33')>1
    assert th+R('0.01')+R('0.13')*R('0.33')<R('1.4')
    assert R('1.4')*R('1.043')<R('1.5')
    print('Delta',Delta.str(8),'nu',nu.str(8),flush=True)

if __name__=='__main__':
    start=perf_counter()
    for base in ['2','e']:
        select(base)
        fit_check()
        core(base)
        path(base)
        inverse_check(base)
        overlap(base)
        constants(base)
    print('passed in %.1fs'%(perf_counter()-start))
