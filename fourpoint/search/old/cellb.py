"""cell.py with bordered root blocks. JSON keys as in cell.py plus border: {"H":1,"d":null,"dpsi":null} and sdfrom: name of a run whose spread sets the fits."""
from cell import *
from border import border
def solve(name,s,cfg,G,c,quiet=False):
    t0=time.monotonic(); _,m=make('case',s['D'],cfg); f=Reduced(m,G); nc=len(f.core)
    lo=np.array([m.bounds[e][0] for e in pairs]); hi=np.array([m.bounds[e][1] for e in pairs])
    if s.get('border'):
        if s.get('sdfrom'): r=np.load(s['sdfrom']+'.res.npz'); mu0,sd0=r['mean'],r['sd']
        else: mu0,sd0=c,.4*(hi-lo)/2
        for B in (s['border'] if isinstance(s['border'],list) else [s['border']]):
            info,F=border(f,m,G,B,np.clip(mu0,lo,hi),np.minimum(sd0,.6*(hi-lo)/2))
            print('border',B,'per root: typical force error',[(q['root'],'%.1e'%q['eps'],'sup %.1e'%q['sup']) for q in info],'core',nc,'->',len(f.core),flush=True)
    if s.get('angles'):
        from anglerows import addangles
        if s.get('sdfrom'): r=np.load(s['sdfrom']+'.res.npz'); mu0,sd0=r['mean'],r['sd']
        else: mu0,sd0=c,.4*(hi-lo)/2
        info=addangles(f,m,G,s['angles'],mu0,sd0); print('angles: vertex, degree, sup error, typical error',[(a,b,'%.1e'%x,'%.1e'%y) for a,b,x,y in info],'core',nc,'->',len(f.core),flush=True)
    h=NT(f); print(name,'group',len(G),'shapes',f.n,h.ng,len(f.b),len(f.local),'build %.0f'%(time.monotonic()-t0),flush=True)
    best=-1e30
    for i in range(s.get('iters',70)):
        if Path(name+'.stop').exists(): break
        try: h.iter()
        except (ValueError,np.linalg.LinAlgError) as e: print('stop',str(e)); break
        pp,dd,gap,r1,r2=h.cost()
        if i%4==3 or i>30: print('%d %.0f pp %.7f dd %.7f gap %.1e %.1e %.1e'%(i+1,time.monotonic()-t0,pp-E0,dd-E0,gap,r1,r2),flush=True)
        if r2<1e-4 and dd>best: best=dd; np.save(name+'.npy',h.z); np.save(name+'x.npy',h.x)
        if r2<1e-6 and r1<1e-5 and (pp-dd<1e-6 or (pp-E0<-.0003 and pp-dd<.004*abs(pp-E0))): break
    mu,sd=means(f,h,lo,hi)
    np.savez(name+'.res.npz',best=best-E0,mean=mu,sd=sd,c=c,lo=lo,hi=hi,lam=s['lam'])
    d2=((mu-c)**2+sd**2).sum()
    print('RESULT %s bound-E0 %.6f  -> radius %.4f | pseudo delta2 %.4f (mean part %.4f) pseudo energy %.6f | time %s'%(name,best-E0,np.sqrt(max(0,(U-best)/s['lam'])) if s['lam'] else 0,d2,((mu-c)**2).sum(),pp-E0+s['lam']*d2,{k:round(v) for k,v in h.tm.items()}),flush=True)
    if s.get('angles'):
        info,base,tl=f.angles; z=h.z[base:base+2*len(info)]; print('angle multipliers',[(q[0],round(float(z[2*a]-z[2*a+1]),4)) for a,q in enumerate(info)],'cost of tolerance %.5f'%sum(t*(z[2*a]+z[2*a+1]) for a,t in enumerate(tl)))
    if s.get('border'):
        for q in f.border[0]:
            u=q['n']; Zb=mat(h.z[q['start']:q['start']+u*(u+1)//2],u); Sb=mat(h.s[q['start']:q['start']+u*(u+1)//2],u); print('root',q['root'],'corner multiplier %.3g'%(Zb[-1,-1]*q['scP']**2),'E|P|^2 bound %.2e'%(Sb[-1,-1]/q['scP']**2),'cost %.5f'%(Zb[-1,-1]*Sb[-1,-1]))
    k=np.argsort(-np.abs(mu-c))[:8]; print('largest shifts',[(int(I[i]),int(J[i]),round(float(c[i]),3),round(float(mu[i]),3),round(float(sd[i]),3)) for i in k])
    return m,f,h,best
if __name__=='__main__':
    name=sys.argv[1]; s=json.loads(sys.argv[2]) if sys.argv[2][0]=='{' else json.loads(Path(sys.argv[2]).read_text())
    cfg,G,c,lo,hi=setup(name,s); solve(name,s,cfg,G,c)
