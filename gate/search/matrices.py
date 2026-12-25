"""Generate optional numerical matrices under gate/proposed using extend21's search."""
import json,lzma
from pathlib import Path
import numpy as np
gate=Path(__file__).resolve().parents[1]
src=(gate.parent/'extend21/propose.py').read_text()
early=src[:src.index("print('compute fourth order'")]
# Use only the earlier proposal functions. Give the soft linear block a separate weight.
def load(src):
    context={'__file__':str(gate/'proposals.py')}
    exec(compile(src,'extend21/propose.py','exec'),context)
    return context
def transverse():
    Q=load(early.replace('(γ-R*R*η)','(11-R*R*η)'))
    par=Q['correct'](4)
    ps=Q['ps']
    ps.polys(*par)
    _,W=Q['optimize']([[-.22,1.5],[1.5,.45]],10,35,par,(ps.A2,ps.A3),R=.232,count=95)
    with lzma.open(gate/'proposed/transverse.xz','wt',preset=4) as f:
        np.savetxt(f,np.rint(W[9*57:]*1.e8),fmt='%d')
def affine():
    Q=load(early.replace("base.setup('saddle')","base.setup('saddle',k=14)").replace('base.arrays()','base.arrays(k=14)'))
    out=[]
    for xi,r in [(2.6,.440),(1.8,.351),(1.5,.292),(1.290,.267),(1.220,.247)]:
        nu=np.ceil(.875*r*1000)/1000
        lam,Mc,K,best,eig=Q['subject'](xi,7,report=True,a=nu)
        assert best[0]>r
        out.append([round(xi*1000),round(r*1000),round(nu*1000),round(best[1]*1000),np.rint(np.vstack((lam,Mc))*1e10).astype("int64").tolist()])
    with lzma.open(gate/'proposed/affine.xz','wt') as f:json.dump(out,f)
def aggregate():
    # The numerical basis for this step is the same construction used by stability.
    old=(gate.parent/'stability/search/propose_basis.py').read_text()
    old=old.replace('3.9','4.35').replace('.95*','.70*')
    exec(compile(old,'stability/search/propose_basis.py','exec'),{'__file__':str(Path(__file__).resolve())})
    with lzma.open(gate/'proposed/rigidity.xz') as f:data=json.load(f)
    with lzma.open(gate/'proposed/aggregate.xz','wt') as f:
        json.dump([13000,700,4350,255,291,4572,data],f,separators=(',',':'))
if __name__=='__main__':
    import sys
    {'transverse':transverse,'affine':affine,'aggregate':aggregate}[sys.argv[1]]()
