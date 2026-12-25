"""Numerical proposal from a full symmetric labelled relaxation."""
from central import *
import json
E=json.load(open('../../../joint/events.json'))
def centercfg2(name,w,D,L,c,mode):
    group=[p.tolist() for p in groupof(8)]
    center=np.round((Z@Z.T)[I,J],10)
    cf.centers=[Q(int(round(t*1.e10)),10**10) for t in center]
    assert all(cf.centers[pairs.index(move(e,p))]==cf.centers[k] for k,e in enumerate(pairs) for p in group)
    bounds=[]
    for i,t in enumerate(cf.centers):
        a,b=[Q(x,10**6) for x in E['envelope'][i]]
        if t>Q('.55'):
            k=next(k for k,u in enumerate([.610,.642,.65,.68,.72]) if float(t)<u)
            if mode.startswith('flo'):
                floors=[int(x) for x in mode[3:].split('_')]
                if k<len(floors):a=max(a,Q(floors[k],1000))
        bounds.append((a,b))
    cfg=cf.config(name,bounds,c,L,D)
    cfg['box_products']=True
    return cfg,group
import central
central.centercfg=centercfg2
if __name__=='__main__': run()
