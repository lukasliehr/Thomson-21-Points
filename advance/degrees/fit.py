"""One LP per average pattern mix. For numerical discovery only."""
from pathlib import Path
import numpy as np,itertools
from scipy.optimize import linprog
from numpy.polynomial.legendre import legvander
pairs=[0,101,202,210,311,320,412,420,421,430]
interval=[(-1,.020),(-.821,.398),(-.73,.351),(-.707,.546),(-.454,.398),(-.707,.485),(.23,.351),(.23,.40),(.23,.398),(-.454,.40)]
def load(name):
    t=np.load(name+'.npz'); ok=~t['fail']
    D=t['D'][ok];a=t['face'][ok]
    q=t['cn'][ok]
    h=np.stack([(D==k).sum(1)for k in range(4,9)],1)
    f=np.sort(a,axis=2)@np.array([25,5,1])
    fac=[k for k in itertools.combinations_with_replacement(range(4,9),3)]
    fq=np.stack([(f==25*u+5*v+w).sum(1)for u,v,w in fac],1)
    ps=np.stack([(q==k).sum(1)for k in pairs],1)
    assert np.all(fq.sum(1)==38) and np.all(ps.sum(1)==153)
    return h,fq,ps
fac=np.array([k for k in itertools.combinations_with_replacement(range(4,9),3)])-4
def grid(n):
    v=np.r_[np.linspace(.299,.439999,n//3),np.linspace(.44,.792,n-n//3)]
    a,b,c=np.array(np.meshgrid(v,v,v)).reshape(3,-1)
    w=(a<.44)*1+(b<.44)+(c<.44)
    h=.806**2;r=1-h
    p,q,s=a-h,b-h,c-h
    ok=(w==0)|((w<3)&(r**3+2*p*q*s-r*(p*p+q*q+s*s)>=0))
    return np.array([a[ok],b[ok],c[ok]]).T
def fit(data,n,K=10):
    h,fq,ps=data
    p=grid(n)
    a=p;b=np.roll(p,1,1);c=np.roll(p,-1,1)
    d=np.sqrt(1+2*a*b*c-a*a-b*b-c*c)
    angles=np.arccos((a-b*c)/np.sqrt((1-b*b)*(1-c*c)))
    L=legvander(p,K)[:,:,1:].sum(1)
    f=.5*(1/np.sqrt(2-2*a)).sum(1)
    angles0=np.array([(angles@np.eye(5)[u])for u in fac])
    # z_k*J and (A-beta)^2
    beta=np.arange(-4,7.1,1)
    pextra=np.column_stack([d[:,0]/1.*(1/np.sqrt(1-p*p)).sum(1),((b+c)/np.sqrt(2+2*a)).sum(1),(((b+c-a-1)/d)*(a<.44)).sum(1),.5*(p<.44).sum(1),.5*(p<.44).sum(1),np.zeros(len(p))])
    extra=np.c_[pextra,np.zeros((len(p),5))]
    na=len(beta)
    cols=6+5+K*(1+na)
    V=np.c_[np.full(6,0.)]
    base=np.r_[0.,0.,0.,10,7,5,2*np.pi*h,np.full(K,21.),np.repeat(114+21*beta**2,K)]
    def Xp(idx):
        c=pairs[idx]//100;r=pairs[idx]//10%10
        a,b=interval[idx];t=np.linspace(a,b,500)
        v=np.zeros((len(t),cols))
        v[:,0]=-r*np.sqrt(2-2*t);v[:,1]=-r*np.sqrt(2+2*t)
        v[:,3:6]=(t[:,None]>=.44)*[2,1,1]
        z=-2*legvander(t,K)[:,1:]
        v[:,11:11+K]=z;v[:,11+K:]=np.tile(c*z,na)
        return 1/np.sqrt(2-2*t),v
    P=[Xp(j)for j in range(len(pairs))]
    H=np.array([fq,ps],dtype=object) if False else np.r_[fq,ps]
    feat=np.r_[1,2-2*beta]
    def obj(x):
        co=feat@x[11:].reshape(-1,K)
        y=f+extra[:,:6]@x[:6]-L@co
        val=y[None,:]+x[6:11][fac]@angles.T
        j=np.argmin(val,1);v=val.min(1)
        M=np.c_[extra[j,:6],angles0[np.arange(len(fac)),j],-(feat[None,:,None]*L[j,None,:]).reshape(len(j),-1)]
        b=list(f[j])
        for ff,m in P:
            z=ff+m@x;j=z.argmin()
            b.append(ff[j]);v=np.r_[v,z[j]];M=np.vstack((M,m[j]))
        return v,np.array(b),M
    x=np.zeros(cols);x[11:17]=np.array([.551,.448,.342,.227,.122,.018])**2
    yy=np.full(45,10.)
    mats=[];rhs=[]
    for jj in range(200):
        v,b,M=obj(x)
        val=v@H-base@x-167.6416224
        if jj%5==0:print(jj,round(val,7),round(np.max(yy-v),9),flush=True)
        if np.max((yy-v)*(H>0))<1e-8:break
        take=(yy-v>1e-8)&(H>0)
        mats.append(np.c_[-M,np.eye(len(v))][take]);rhs.append(b[take])
        res=linprog(np.r_[base,-H],A_ub=np.vstack(mats),b_ub=np.hstack(rhs),bounds=[(0,.5)]*6+[(-1,1)]*5+[(0,1)]*(cols-11)+[(-50,50)]*len(v))
        assert res.success
        x=res.x[:cols];yy=res.x[cols:]
    print('value',val,'dual',res.fun,'coef',x[:11],x[11:].reshape(-1,K).round(5),flush=True)
    return x,v,base
if __name__=='__main__':
    import sys
    d=load('ten8')
    x,v,b=fit([t.mean(0) for t in d],int(sys.argv[1]))
    for g in ['ten8','ten7']:
        h,F,P=load(g)
        s=F@v[:len(fac)]+P@v[len(fac):]-(h-h.mean(0))@(2*np.pi*x[6:11])-b@x-167.6416224
        print(g,np.percentile(s,[0,10,50,90,100]),(s>0).mean())
    np.savez('optimum',x=x,v=v,b=b)
