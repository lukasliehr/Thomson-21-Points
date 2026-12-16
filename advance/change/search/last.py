from closing import *
import test
def trial(v):
    j=20;e=19;k=21;r=rows[j];fs=c.faces(r)
    D=json.loads(Path('allowed.json').read_text())[j];f,m=condition(r,D['weak'],D['marked'],e,k)
    b=np.array(m,'i')
    for lib in [test.lib,c.lib]:lib.setforbid(b.ctypes.data)
    test.lib.setprice(0,0,1)
    pool=[];vec=[]
    raw=Path('deep20').read_bytes()
    for i in range(0,len(raw),5336):
        x=raw[i:i+5336]
        pool.append(c.assess(r,x,b''));vec.append(x)
        ok,t,d=run(fs,pool,f)
    if v>=0:
        choices=sorted([k for k in range(57)if not f[k]],key=lambda k:d[k][1]-d[k][0],reverse=True)
        a=choices[v//2];f[a]=v%2+1
    else:a=-1
    y=np.load('fin20.npy')
    for it,h in enumerate([[0,500,1300,1450,380],[0,0,1150,1590,640],[0,400,1650,1400,920]] if v<0 else [[550,690,490,0,0],[0,750,1420,1300,180]]):
        rep=np.zeros(6);z=np.array(f,'i');steps=np.array(h,'i4')
        test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,z.ctypes.data,rep.ctypes.data)
        y[988]=0;x=vector(y)
        pool.append(c.assess(r,x,b''));vec.append(x)
        ok,t,d=run(fs,pool,f)
        print(v,a,it,ok,round(t/2**52,8),round(float(rep[-1]),8),f.count(1),f.count(2),flush=True)
        if ok:break
    Path(f'last{v}').write_bytes(b''.join(vec[6:]))
    if v<0:np.save('updated20',y)
if __name__=='__main__':
    setup()
    with mp.get_context('fork').Pool(9)as team:team.map(trial,range(-1,8),chunksize=1)
