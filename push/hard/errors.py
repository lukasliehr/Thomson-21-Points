from fractions import Fraction as Q
import numpy as np,sys,math,itertools
P=1<<28
def floor_sqrt(x):return Q(math.isqrt(x*10**12//1),10**6)
def boxes(n):
    assert n%8==0
    k=n//8;a=Q(44,100);step=Q(352,1000*n)
    table=np.zeros((k,k,k,4),'i4')
    for ijk in itertools.combinations_with_replacement(range(k),3):
        v=[(a+8*i*step,a+8*(i+1)*step)for i in ijk]
        d=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in itertools.product(*v))
        assert d>0
        l=v[0][0];b=v[-1][1];r=max(b-l*l,b*b-l);f=1-b*b
        t=floor_sqrt(d);g=floor_sqrt(f)
        angle=r/(d*t)+2*((b/f+2*b*r/f**2)/t+r*r/(f*d*t))
        axial=3*(2*b)/(2+2*l)**2/floor_sqrt(2+2*l)
        trans=3*(b-l)/(2-2*b)**2/floor_sqrt(2-2*b)
        height=2*(1-l*l)/(d*t)+(1-l*l)**2/(d*t*g)+2*b*r/(t*f*g)+(1+2*b*b)/(f**2*g)
        q=[math.ceil(P*step*step*h/8)for h in (angle,axial,trans,height)]
        assert min(q)>=0 and max(q)<1<<18
        for perm in set(itertools.permutations(ijk)): table[perm]=q
    table.tofile(f'err{n}.bin')
if __name__=='__main__':boxes(int(sys.argv[1])if len(sys.argv)>1 else 192)
