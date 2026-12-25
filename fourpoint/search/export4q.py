"""Rational certificate from a run of quad.py (option noorient): export4q.py NAME [bits]"""
import sys; from pathlib import Path
sys.path[:0]=[str(Path(__file__).resolve().parent)]
sys.path[:0]=[str(Path(__file__).resolve().parent.parent/'sdp/entry/search')]
from quad import *
import quad,scipy.linalg as la,gzip
import check4,lzma,certlib,check16
check16.use_gmpy2(); from fractions import Fraction
def clusterfile(f,z,bits,G):
    """integer factors of the cluster matrices in the plain basis of Chebyshev products"""
    out=[]
    for vs,lst in f.quads:
        h=max(d for d in range(2,7) if len(mono(d))==lst[0]['n']); bl=[]; assert mono(h)==check4.basis(h)
        for q,b in enumerate(lst):
            k=b['n']; o=b['off']; Zb=mat(z[o:o+k*(k+1)//2],k); deg=max(d for d in range(0,7) if len(mono(d))==k); w,Q_=np.linalg.eigh((Zb+Zb.T)/2); w=np.maximum(w,0); keep=w>1e-15*max(w[-1],1e-300); F=(Q_[:,keep]*np.sqrt(w[keep])).T*np.array([nrm(e) for e in mono(deg)])
            ww=b['w']
            if isinstance(ww,list) and ww[0]=='minor': W=det4(prods(f.model,vs))[1](tuple(ww[1])); F=F/np.sqrt(sum(abs(v) for v in W.values()))
            elif isinstance(ww,list) and ww[0]=='hyp': W=hyppoly(f.hyps[ww[1]],vs,prods(f.model,vs)); F=F/np.sqrt(sum(abs(v) for v in W.values()))
            elif ww=='orient': raise ValueError('orientation weights are not supported by the checker')
            bl.append(dict(w=ww,deg=deg,F=dict(e=bits,m=[[int(v) for v in r] for r in np.rint(F*2.**bits).astype(object)])))
        out.append(dict(v=[int(v) for v in vs],h=int(h),blocks=bl,q=None))
    return dict(format='four-point-clusters-1',permutations=[list(map(int,p)) for p in G],clusters=out,**(dict(hypotheses=f.hyps) if f.hyps else {}))
def _mult(a):
    """choose q_c so that the genuinely four-point part of P_c + q_c D_c is as small as possible; returns the exact h_T as well"""
    rec,pair,bits,hy=a; P=check4.cluster_poly(rec,pair,hy); E=check4.basis(2*rec['h']-4); t=[]
    for q,(a,b) in enumerate(check4.ED): pr=pair[(rec['v'][a],rec['v'][b])]; t.append({check4.O6:float(pr['mid']),tuple(1 if z==q else 0 for z in range(6)):float(pr['rad'])})
    o={check4.O6:1.}; Gm=[[o if a==b else t[check4.ED.index((min(a,b),max(a,b)))] for b in range(4)] for a in range(4)]
    def det(M):
        if len(M)==1: return dict(M[0][0])
        r={}
        for c in range(len(M)): check4.cadd(r,pmul(M[0][c],det([x[:c]+x[c+1:] for x in M[1:]])),(-1)**c)
        return r
    D=det(Gm); four=lambda e:not any(all(set(check4.ED[q])<=set(T) for q in range(6) if e[q]) for T in check4.TR); cols=[pmul(D,{e:1.}) for e in E]; rows=sorted({e for c in cols for e in c if four(e)}|{e for e in P if four(e)}); ix={e:i for i,e in enumerate(rows)}; A=np.zeros((len(rows),len(E))); b=np.zeros(len(rows))
    for j,c in enumerate(cols):
        for e,v in c.items():
            if e in ix: A[ix[e],j]=v
    for e,v in P.items():
        if e in ix: b[ix[e]]=float(v)
    q=-np.linalg.lstsq(A,b,rcond=None)[0]; rec=dict(rec,q=dict(deg=2*rec['h']-4,e=bits,m=[int(v) for v in np.rint(q*2.**bits).astype(object)])); H,l=check4.split(check4.cluster_poly(rec,pair,hy)); return rec,H,l,float(np.abs(b).sum())
def multipliers(obj,pair,bits,jobs):
    import multiprocessing as mp_
    with mp_.get_context('fork').Pool(jobs) as p: res=p.map(_mult,[(r,pair,bits,obj.get('hypotheses',[])) for r in obj['clusters']],chunksize=1)
    obj['clusters']=[r[0] for r in res]; print('largest four-point part %.1e, remainders %.1e in total'%(max(r[3] for r in res),sum(float(r[2]) for r in res)),flush=True); return res
if __name__=='__main__':
    name=sys.argv[1]; bits=int(sys.argv[2]) if len(sys.argv)>2 else 48; t0=time.time(); G=perm8
    cfg=json.loads(Path(name+'.json').read_text()); z=np.load(name+'.npy'); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,G); base=len(f.b); f.model=m
    log=Path(name+'.quads').read_text() if Path(name+'.quads').exists() else None; cl,h_,*hy=json.loads(log); f.hyps=hy[0] if hy else []; addquads(f,m,[tuple(v) for v in cl],h_,None,hyps=f.hyps); print('expanding',len(f.quads),'clusters',flush=True)
    obj=clusterfile(f,z,bits,G)
    pair={tuple(map(int,k.split(','))):dict(mid=(Fraction(str(v[0]))+Fraction(str(v[1])))/2,rad=(Fraction(str(v[1]))-Fraction(str(v[0])))/2) for k,v in cfg['pair_bounds'].items()}; Q=check16.Q
    pair={k:dict(mid=Q(v['mid'].numerator,v['mid'].denominator),rad=Q(v['rad'].numerator,v['rad'].denominator)) for k,v in pair.items()}
    jobs=int(os.environ.get('NTHREAD','4')); res=multipliers(obj,pair,bits,jobs); acc={}; loss=0.
    for rec,H,l,_ in res: loss+=float(l); check4.images(rec['v'],H,G,acc)
    print('clusters expanded, total remainder %.2e, %.0fs'%(loss,time.time()-t0),flush=True)
    F=f.full; zz=f.expand(z[:base]); H=np.zeros(m.neq)
    for tr,h in acc.items():
        o=m.eq_by['T_'+'_'.join(map(str,tr))]['off']
        for e,v in h.items(): H[o+m.rowid[e]]+=float(v)
    # same reconstruction of the shares as in forms.py, with the cluster polynomials added to the triple equations
    BP=m.BP
    class Shift:
        def __matmul__(s,ps): return BP@ps+H
    m.BP=Shift(); v,ps=F.recons(zz); m.BP=BP; print('coefficient residual',np.linalg.norm(m.BF@v+BP@ps+H-m.rhs),flush=True)
    fs=certlib.factors_from_solution(m,ps,0); fc=certlib.floatcert(m,cfg,certlib.shares_of(m,v),fs); certlib.write_cert(fc,name+'.cert.json.gz',bits)
    with lzma.open(name+'.clusters.json.xz','wt',preset=3) as fh: json.dump(obj,fh,separators=(',',':'))
    ct=check16.Cert(json.loads(gzip.decompress(Path(name+'.cert.json.gz').read_bytes()))); check16.compare_cfg(ct,name+'.json'); r=check4.verify(ct,json.loads(lzma.open(name+'.clusters.json.xz').read()),jobs=jobs); print({k:float(x) for k,x in r.items()}); print('VERIFIED bound - E* %.9f, minus U %.9f, time %.0fs'%(float(r['bound'])-E0,float(r['bound'])-U,time.time()-t0))
