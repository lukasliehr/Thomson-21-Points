"""Generate certified common-edge cost tables on a coarse partition of the fine grids."""
from prices import *
def build(n,desc,r1,r2):
    grid,V,X,valid,ca,cb,r=geom(n)
    row=json.loads(Path(desc).read_text())
    L,z,q,p=(row[key]for key in ['angle','z','weak','link'])
    assert len(L)==5 and all(0<=j<=S for j in L+z+[q,p]) and 1<=len(z)<=18
    phi=np.array(radial(grid,z,P),dtype='i8')
    assert abs(phi).max()<2*P
    H=phi*S+np.array([t[2]for t in grid],dtype='i8')*p*P
    base=(H[:,None,None]+H[None,:,None]+H[None,None,:]).ravel()
    base+=2*q*X[:,:3].sum(1)
    angle=V[:,0::4][:,:3].astype('i8')
    err=V[:,12].astype('i8')
    k=n//3;assert all(t[2]==(i<k) for i,t in enumerate(grid))
    bins=[]
    for a,b,v in [(0,k-1,r1),(k,n-1,r2)]:
        h=[a+(b-a)*i//v for i in range(v+1)]
        bins.extend([slice(x,y+1) for x,y in zip(h,h[1:])])
    def costs(ds):
        weights=[L[d]for d in ds]
        y=base.copy()
        for j in range(3):y+=angle[:,j]*(2*weights[j])
        y-=2*(sum(weights)-3*min(weights))*err
        f=np.full(len(y),2**61,dtype='i8')
        f[valid]=y[valid]
        x=y[ca];diff=y[cb]-x
        cut=diff>0
        np.minimum.at(f,ca[cut],x[cut]+(diff[cut]>>16)*r[cut])
        f=f.reshape(n,n,n)
        for j in range(3):
            f=np.stack([f[s].min(0) for s in bins],axis=2)
        return np.minimum(f//(2*P),900000000)
    out={}
    for ds in itertools.combinations_with_replacement(range(5),3):
        value=costs(ds)
        for perm in itertools.permutations(range(3)):
            # Taking orientations separately avoids any assumptions on rounded symmetry.
            name=tuple(ds[j]for j in perm)
            c=value.transpose(perm)
            if name in out:c=np.minimum(out[name],c)
            out[name]=c
    A=np.stack([out[ds]for ds in itertools.product(range(5),repeat=3)])
    assert abs(A).max()<10**9
    # Use the same nonedge and vertex constants as prices.py and verify matching inputs.
    meta=json.loads(Path('price.json').read_text())[0]
    assert [int(out[ds].min()) for ds in itertools.combinations_with_replacement(range(5),3)]==meta['fs']
    with open(f'cube{len(bins)}.bin','wb')as f:
        np.array([len(bins),r1,meta['base'],*meta['v']],'i8').tofile(f)
        np.ascontiguousarray(A,dtype='i4').tofile(f)
    print('Cube',n,len(bins),A.min(),A.max(),flush=True)
if __name__=='__main__':build(int(sys.argv[1]),sys.argv[2],*map(int,sys.argv[3:]))
