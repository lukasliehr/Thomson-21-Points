"""interior-point solver for split.Model (cluster pieces tied by matching constraints); numerical proposals only"""
import sys,os,json,time,ctypes as ct
from pathlib import Path
import numpy as np
import fastnt
from fastnt import FNT,P,I32,I64,NTH,kl,cho,POOL,HERE
cs=ct.CDLL(str(HERE/'csys.so')); cs.cs_new.restype=ct.c_void_p
E0=167.64162239927044; U=167.6416224
class SNT(FNT):
    def __init__(z,m,init=.25,eps=2e-13):
        m.eqs={}; FNT.__init__(z,m,init,eps); z.m=m; key={(kind,t):g for g,(kind,t,_) in enumerate(m.local,1)}; z.sys=None
        if not m.cs: return
        me=[];p=[];ci=[];Rc=[];ps=[0];w=[];ho=[];mm=[];rows=[];R=[];Rp=[];Rk=[];uo=[]
        for c in m.cs:
            me.append(c['me']); p.append(len(c['cv'])); ci.append(I32(m.coreid[c['cv']])); assert (ci[-1]>=0).all(); Rc.append(np.ascontiguousarray(c['Rc'].T))
            K=np.zeros((c['me'],)*2)
            for q in c['pieces']:
                g=key[q['key']]; z.me[g]=-1; assert np.array_equal(z.pr[g],q['vars']); w.append(len(q['vars'])); ho.append(int(z.aux[8][g])); uo.append(int(z.voff[g])); mm.append(len(q['rows'])); rows.append(I32(q['rows'])); T_=q['Rt']; Rp.append(I32(T_.indptr)); Rk.append(I32(T_.indices)); R.append(np.ascontiguousarray(T_.data,dtype=float)); K[np.ix_(q['rows'],q['rows'])]+=(q['R']@T_).toarray()
            c['Ki']=np.linalg.inv(K); ps.append(len(w))
        z.keepcs=(ci,Rc,rows,R,Rp,Rk); pt=lambda L:(ct.c_void_p*len(L))(*[a.ctypes.data for a in L]); z.goff=I64(np.r_[0,np.cumsum(me)][:-1]); z.gcs=np.zeros(sum(me)); a=[I32(me),I32(p),I32(ps),I32(w),I64(ho),I32(mm),I64(uo)]; z.keepa=a; z.kp=(pt(ci),pt(Rc),pt(rows),pt(R),pt(Rp),pt(Rk))
        z.sys=cs.cs_new(len(me),P(a[0]),P(a[1]),z.kp[0],z.kp[1],P(a[2]),P(a[3]),P(a[4]),P(a[5]),z.kp[2],z.kp[4],z.kp[5],z.kp[3],P(a[6]),P(z.goff),ct.c_long(z.ng),NTH); z.fixeq()
    def fixeq(z):
        if not getattr(z,'sys',None): return
        def one(c):
            e=c['Rc']@z.x[c['cv']]+c['rho']
            for q in c['pieces']: e[q['rows']]+=q['R']@z.x[q['vars']]
            l=c['Ki']@e
            for q in c['pieces']: z.x[q['vars']]-=q['Rt']@l[q['rows']]
            return np.abs(e).max()
        z.drift=max(POOL.map(one,z.m.cs))
    def homog(z,u):
        """projection of a direction onto the kernel of the matching constraints (in place)"""
        def one(c):
            e=c['Rc']@u[c['cv']]
            for q in c['pieces']: e[q['rows']]+=q['R']@u[q['vars']]
            l=c['Ki']@e
            for q in c['pieces']: u[q['vars']]-=q['Rt']@l[q['rows']]
            return np.abs(e).max()
        z.viol=max(POOL.map(one,z.m.cs)); return u
    def canon(z,r):
        if not getattr(z,'sys',None): return r,[]
        r=r.copy()
        def one(c):
            e=np.zeros(c['me'])
            for q in c['pieces']: e[q['rows']]+=q['R']@r[q['vars']]
            l=c['Ki']@e
            for q in c['pieces']: r[q['vars']]-=q['Rt']@l[q['rows']]
            return l
        L=list(POOL.map(one,z.m.cs))
        for c,l in zip(z.m.cs,L): np.add.at(r,c['cv'],-(c['Rc'].T@l))
        return r,L
    def build(z):
        t=time.time(); kl.k_asm(ct.c_void_p(z.h),P(z.D),P(z.big)); z.tm['asm']+=time.time()-t; t=time.time(); bad=kl.k_elim(ct.c_void_p(z.h),P(z.big),ct.c_double(z.eps),P(z.voff),P(z.scal),P(z.me),z.pR,z.pYq,z.pWq,z.pLq)
        if not bad and z.sys: bad=cs.cs_factor(ct.c_void_p(z.sys),P(z.big),ct.c_double(z.eps))
        if bad: raise ValueError(('local',bad))
        if z.sys: cs.cs_scatter(ct.c_void_p(z.sys),P(z.big))
        z.tm['elim']+=time.time()-t; t=time.time(); g=z.ng; G=z.big[:g*g].reshape(g,g); z.gre=1/np.sqrt(np.maximum(np.diag(G),1e-20)); c=np.linspace(0,g,4*NTH+1).astype(int)
        def sc(k): a,b=c[k],c[k+1]; G[a:b,:b]*=z.gre[a:b,None]*z.gre[None,:b]
        list(POOL.map(sc,range(4*NTH))); err=cho.chol(g,int(os.environ.get('BLOCK','512')),NTH,P(z.big)); z.tm['factor']+=time.time()-t
        if err: raise ValueError(('core',err,g))
    def kkt0(z,r):
        if not z.sys: return FNT.kkt0(z,r)
        rl=r[z.prall].copy(); yc=r[z.f.core].copy(); a=(P(z.me),z.pYq,z.pWq,z.pLq,P(z.moff),P(z.gq)); kl.k_fwd(ct.c_void_p(z.h),P(z.big),P(z.voff),P(z.scal),P(rl),P(yc),*a); cs.cs_fwd(ct.c_void_p(z.sys),P(rl),P(z.gcs),P(yc))
        g=z.ng; F=z.big[:g*g].reshape(g,g).T; t=z.tri(F,z.gre*yc,True); xc=z.gre*z.tri(F,t,False); kl.k_back(ct.c_void_p(z.h),P(z.big),P(z.voff),P(z.scal),P(rl),P(xc),*a); cs.cs_back(ct.c_void_p(z.sys),P(rl),P(z.gcs),P(xc)); out=np.empty_like(r); out[z.f.core]=xc; out[z.prall]=rl; return z.homog(out)   # every search direction satisfies the constraints exactly, otherwise the scaling amplifies the error
    def cost(z):
        f=z.f; r,L=z.canon(f.c-z.Aty(z.z)); z.dres=np.linalg.norm(r); return f.f0+z.x@f.c,f.f0-z.z@f.b-sum(l@c['rho'] for l,c in zip(L,z.m.cs)),z.s@z.z/z.nu,np.linalg.norm(z.Ax(z.x)+f.b-z.s),np.linalg.norm(r)
def solve(name,m,s):
    """s: iters, target (stop once the dual exceeds it), warm, mid, rel"""
    t0=time.monotonic(); h=SNT(m); print(name,'core',h.ng,'storage %.1f GB'%(h.tot*8e-9),'setup %.0f'%(time.monotonic()-t0),flush=True); best=-1e30; pp=0.
    if s.get('warm'): w=np.load(s['warm']); h.x,h.z,h.s=w['x'].copy(),w['z'].copy(),w['s'].copy(); print('warm start',['%.3g'%v for v in h.cost()])
    for i in range(s.get('iters',80)):
        if Path(name+'.stop').exists(): break
        try: a=h.iter()
        except (ValueError,np.linalg.LinAlgError) as e: print('stop',str(e)); break
        pp,dd,gap,r1,r2=h.cost()
        if i%5==4 or i>34: print('%d %.0f pp %.6f dd %.6f gap %.1e res %.1e %.1e step %.2f %.2f cg %d %.0e viol %.0e extra %d'%(i+1,time.monotonic()-t0,pp-E0,dd-E0,gap,r1,r2,a[0],a[1],h.cg,h.lsr,getattr(h,'viol',0.),getattr(h,'extra',0)),flush=True)
        if s.get('mid') and not Path(name+'.mid.npz').exists() and gap<s['mid'] and r1<1e-3: np.savez(name+'.mid.npz',x=h.x,z=h.z,s=h.s)
        if r2<1e-4 and dd>best: best=dd; np.save(name+'.npy',h.z); np.save(name+'x.npy',h.x)
        if s.get('target') is not None and r2<2e-6 and dd-E0>s['target']+s.get('spare',1e-4): print('target reached'); break
        if gap<1e-9 and r2>1e-6 and dd<best: print('numerical floor'); break
        if r2<2e-6 and r1<1e-5 and (pp-dd<1e-6 or pp-dd<s.get('rel',.01)*abs(pp-E0)): break
    np.save(name+'x.npy',h.x)
    if s.get('diag'):
        rows=[]
        for b in m.blocks:
            N=b['n']; q=slice(b['off'],b['off']+N*(N+1)//2); a_,c_=np.tril_indices(N); f_=np.where(a_==c_,1.,2**-.5); Sm=np.zeros((N,N)); Sm[a_,c_]=h.s[q]*f_; Sm=Sm+np.tril(Sm,-1).T; Zm=np.zeros((N,N)); Zm[a_,c_]=h.z[q]*f_; Zm=Zm+np.tril(Zm,-1).T; w=np.linalg.eigvalsh(Sm); rows.append((np.trace(Zm),w[0],w[-1],b['kind'],b.get('tag')))
        rows.sort(key=lambda r:-r[0]); print('largest dual blocks',[('%.1e'%a,'%.0e'%b,'%.0e'%c,d,e) for a,b,c,d,e in rows[:10]]); r=h.canon(h.f.c-h.Aty(h.z))[0]; t=np.argsort(-np.abs(r))[:12]; print('largest dual residuals',[(m.names[i][:3] if m.names[i][0]!='c' else m.names[i][:3],'%.1e'%r[i]) for i in t])
    for c in m.cons: print('constraint',c.get('name'),'multiplier %.5f slack %.5f'%(h.z[c['off']],h.s[c['off']]))
    print('RESULT %s bound-E0 %.6f primal %.6f | %s'%(name,best-E0,pp-E0,{k:round(v) for k,v in h.tm.items()}),flush=True); return h,best
