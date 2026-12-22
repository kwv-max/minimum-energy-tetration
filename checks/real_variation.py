"""Bound the total variation of the actual sequence on [0,1] using centered Taylor coefficients."""
from seam_columns import setup,shapes,corrections,Poly,R
import sys,json
from single_energy import minimum

def norm(p):
    return sum(map(abs,p(Poly([R(1)/2,R(1)/2])).coeffs()),R(0))

def run(base,n):
    data=setup(base,n,100+4*n)
    H=corrections(data)
    prev=Poly([0])
    half=R(1)/2
    blocks={}
    for k in range(1,n+1):
        r,p,V=shapes(data,k)
        h=r*H[k]
        delta=r*V+h-prev
        prev=h
        if k in (12,24,32):
            g,_=minimum(k,data[1])
            f,_=minimum(k-1,data[1])
            diff=g-f
            assert all(delta[i].overlaps(diff[i]) for i in range(2*k))
            assert norm(diff).rel_accuracy_bits()>60
            print('direct difference OK:',base,k,flush=True)
        if k<=8:continue
        b=1<<((k-1).bit_length()-1)
        row=blocks.setdefault(b,[R(0)]*5)
        ub=norm(delta)
        assert delta(0).contains(0) and delta(1).contains(0)
        low=max([abs(delta(i*half/4)) for i in range(1,8)],key=float)
        assert ub>low>0
        vals=[ub,low,norm(r*V),norm(h),norm(V)**(1/R(k))]
        for i,v in enumerate(vals):
            assert v.rel_accuracy_bits()>60,(k,i,v.str(5))
            row[i]=row[i]+v if i<3 else row[i].max(v)
    for b,row in blocks.items():
        print(json.dumps(dict(base=base,start=b+1,end=min(n,2*b),upper=row[0].upper().str(12),values=[float(x) for x in row])),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for base in ['2','e']:run(base,int(sys.argv[1]))
