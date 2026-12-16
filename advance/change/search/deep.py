from closing import *
import test
def evaluate(j,a,src):
    y=np.load(src);y[988]=0
    return y
def job(T):
    j,e,k=T
    r=rows[j];fs=c.faces(r)
    D=json.loads(Path('allowed.json').read_text())[j];f,m=condition(r,D['weak'],D['marked'],e,k)
    b=np.array(m,'i')
    for lib in [test.lib,c.lib]:lib.setforbid(b.ctypes.data)
    test.lib.setprice(0,0,1)
    pool=[];vec=[]
    def attempt(y):
        x=vector(y)
        vc=c.assess(r,x,b'')
        pool.append(vc);vec.append(x)
        t=f[:];ok0,v0,_=run(fs,[vc],t)
        ok,v,d=run(fs,pool,f)
        print(j,len(vec),ok,round(v0/2**52,8),round(v/2**52,8),f.count(1),f.count(2),flush=True)
        return ok
    for src in [f'tr{j}-900.npy',f'tr{j}-1250.npy',f'pen{j}-{e}-{k}.npy']:
        y=evaluate(j,0,src)
        if attempt(y):break
    else:
        y=evaluate(j,0,f'tr{j}-900.npy')
        for h in [[720,1380,980,450,0],[0,900,1650,1450,450],[0,0,1200,1550,750]]:
            rep=np.zeros(6);z=np.array(f,'i');steps=np.array(h,'i4')
            test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,z.ctypes.data,rep.ctypes.data)
            y[988]=0
            if attempt(y):break
        else:
            np.save(f'fin{j}',y)
    Path(f'deep{j}').write_bytes(b''.join(vec))
if __name__=='__main__':
    setup()
    with mp.get_context('fork').Pool(4)as team:team.map(job,items)
