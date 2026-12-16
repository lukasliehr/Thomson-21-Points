"""Symmetric formulation of the N15 block-eliminated three-point relaxation.
Only for discovery. The original, full-size certificate checker is independent.
"""
import numpy as np
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from types import SimpleNamespace
import scipy.sparse as sp
from forms import Forms,svec,mat,tb2
from core import NT
from model import make
import certlib,check16
check16.use_gmpy2()
import sys,time,gzip,json
from pathlib import Path
from config import group,pairs,config,boxes,widths,case,Q
def move(t,p):
    return tuple(sorted(p[i] for i in t))
def axes(t,p):
    # For every source pair the corresponding target pair index.
    e=list(combinations(move(t,p),2))
    return tuple(e.index(move(q,p)) for q in combinations(t,2))
@lru_cache(None)
def move_exps(deg,r):
    E=tb2.mexps(deg);lookup={e:j for j,e in enumerate(E)}
    return [lookup[tuple(e[r.index(j)] for j in range(3))] for e in E]
def key(blk):
    if blk['kind']=='root':return ('root',blk['root'],blk['k'])
    if blk['kind']=='zonal':return ('zonal',blk['deg'])
    if blk['kind']=='gram':return ('gram',blk['tr'],blk['weight'])
    if blk['kind']=='minor':return ('minor',blk['edge'],blk['sign'])
def kept(b,perms):
    k=key(b)
    if k[0]=='zonal':return True
    if k[0]=='root':return all(p[k[1]]>=k[1] for p in perms)
    return all(move(k[1],p)>=k[1] for p in perms)
def lift(b,p,lookup):
    k=key(b)
    if k[0]=='zonal':return b,p
    if k[0]=='root':
        v=lookup['root',p[k[1]],k[2]]
        return v,[v['feats'].index((p[i] if isinstance(i,int) else i,j)) for i,j in b['feats']]
    t=move(k[1],p)
    if k[0]=='minor':return lookup['minor',t,k[2]],range(b['n'])
    ax=axes(k[1],p)
    w=k[2]
    h=w if w in ('one','det') else w[:2]+str(ax[int(w[2])])
    return lookup['gram',t,h],move_exps(b['deg'],ax)
class Reduced:
    def __init__(self,m,perms):
        f=self.full=Forms(m); self.perms=perms
        assert m.sizes==[1]*21
        # Class of each normalized moment under relabelling.
        dest=np.arange(f.n)
        idx={e:ids[0] for kind,e,ids in f.local if kind=='gram'}
        mixed=[e for e in m.exps if sum(v>0 for v in e)>1]
        offs=len(m.exps)-len(mixed)
        indices={e:i for i,e in enumerate(mixed)}
        axe2mixed={}
        for p in perms:
            for e in m.edges:
                assert m.bounds[e]==m.bounds[move(e,p)]
                i=f.eid[e]; j=f.eid[move(e,p)]
                n=2*m.Dm+1
                dest[i:i+n]=np.minimum(dest[i:i+n],j+np.arange(n))
            for t in m.triples:
                ax=axes(t,p)
                if ax not in axe2mixed:
                    axe2mixed[ax]=np.array([indices[tuple(e[ax.index(j)] for j in range(3))] for e in mixed])
                i=idx[t]; j=idx[move(t,p)]
                dest[i:i+len(mixed)]=np.minimum(dest[i:i+len(mixed)],j+axe2mixed[ax])
        assert (dest[dest]==dest).all()
        rep,rev=np.unique(dest,return_inverse=True)
        self.rev=rev
        self.n=len(rep)
        self.c=np.bincount(rev,weights=f.c,minlength=self.n)
        self.f0=f.f0
        self.lookup={key(b):b for b in m.psd}
        self.blocks=[]
        self.by=defaultdict(list);self.ps=[]
        self.globalids=[];off=0;rows=[]
        for blk in m.psd:
            if not kept(blk,perms):continue
            u=blk['n'];length=u*(u+1)//2;ix=slice(off,off+length)
            self.blocks.append((blk,ix)); self.ps.append((u,ix))
            rows.extend(range(blk['off'],blk['off']+length))
            if blk['kind'] in ('root','zonal'):
                self.globalids.extend(range(off,off+length))
            else:
                self.by[key(blk)[:2]].append(dict(blk,off=off))
            off+=length
        self.A=(f.A[rows,:]@sp.csr_matrix((np.ones(f.n),(np.arange(f.n),rev)),shape=(f.n,self.n))).tocsr()
        self.A.sum_duplicates();self.A.eliminate_zeros();self.A.sort_indices()
        self.b=f.b[rows]
        self.core=np.unique(self.A[self.globalids,:].indices)
        self.coreid=np.full(self.n,-1,dtype=int); self.coreid[self.core]=np.arange(len(self.core))
        self.local=[]
        for kind,t,vs in f.local:
            if (kind,t) in self.by:
                self.local.append((kind,t,np.unique(rev[vs])))
        self.nu=sum(n for n,ix in self.ps)
        self.groups={}
        for n,ix in self.ps:self.groups.setdefault(n,[]).append(ix.start)
        for n,ids in self.groups.items():
            self.groups[n]=np.array(ids)[:,None]+np.arange(n*(n+1)//2)
    def expand(self,z):
        f=self.full
        out=np.zeros_like(f.b)
        for b,ix in self.blocks:
            Z=mat(z[ix],b['n'])/len(self.perms)
            for p in self.perms:
                v,j=lift(b,p,self.lookup)
                ii=np.argsort(j);base=v['off']
                out[base:base+ix.stop-ix.start]+=svec(Z[np.ix_(ii,ii)])
        return out
    def recons(self,z):
        return self.full.recons(self.expand(z))
def build(cfg,perms):
    start=time.monotonic()
    _,m=make('case',cfg['D'],cfg)
    print('model',m.neq,'built',time.monotonic()-start)
    f=Reduced(m,perms)
    h=NT(f)
    print('reduced',f.n,h.ng,len(f.b),len(f.local),'built',time.monotonic()-start)
    return m,f,h
def tocert(cfg,m,f,z,out,bits=40):
    v,ps=f.recons(z)
    print('coefresid',np.linalg.norm(m.BF@v + m.BP@ps - m.rhs))
    fs=certlib.factors_from_solution(m,ps,0)
    fc=certlib.floatcert(m,cfg,certlib.shares_of(m,v),fs)
    certlib.write_cert(fc,str(out),bits)
    ct=check16.Cert(json.loads(gzip.decompress(out.read_bytes())))
    check16.compare_cfg(ct,cfg['name']+'.json')
    v=check16.as_fraction(check16.verify(ct)['bound'])
    print('VERIFIED',check16.dec_floor(v,18),'gap',float(v)-167.64162239927044,flush=True)
    return v
