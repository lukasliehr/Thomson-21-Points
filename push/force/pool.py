from explore import *
def read(j):
    r=Path('../order/pass10.g6').read_bytes().splitlines(keepends=True)[j]
    ee,fs=graph(r)
    vec=[]
    for f in sorted(Path('.').glob('case%d*.xz'%j)):
        s=lzma.decompress(f.read_bytes())
        assert s[:37]==r and (len(s)-37)%4880==0
        for i in range(37,len(s),4880):vec.append((f.name,i,s[i:i+4880]))
    return r,ee,fs,vec
def job(e):
    _,_,x=e
    return assess(row,x)
if __name__=='__main__':
    init()
    row,ee,fs,V=read(0)
    with mp.get_context('fork').Pool(5) as team:vc=team.map(job,V)
    import pickle
    Path('vc').write_bytes(pickle.dumps(vc))
    fixed=[0]*57;ok,value,delta=run(fs,vc,fixed)
    print('root',ok,value/2**52,fixed)
    print([(i,f,a,round(v/2**52,6))for i,((f,a,x),(v,c))in enumerate(zip(V,vc))])
    if not ok:
        for i,(l,h)in enumerate(delta):
            if fixed[i]:continue
            print(i,ee[i],round(l/2**52,6),round(h/2**52,6))
