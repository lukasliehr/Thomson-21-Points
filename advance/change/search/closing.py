from test import *
import test,json
from constrain import condition
def runone(arg):
    j,e,k,h=arg
    r=rows[j]
    D=json.loads(Path('allowed.json').read_text())[j]
    f,m=condition(r,D['weak'],D['marked'],e,k)
    z=np.array(f,'i');b=np.array(m,'i')
    for lib in [test.lib,c.lib]:lib.setforbid(b.ctypes.data)
    test.lib.setprice(0,0,1)
    y=np.load(f'pen{j}-{e}-{k}.npy');y[988]=0
    rep=np.zeros(6);steps=np.array(h,'i4')
    test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,z.ctypes.data,rep.ctypes.data)
    y[988]=0
    x=vector(y)
    ok,v,d=run(c.faces(r),[c.assess(r,x,b'')],f)
    print(j,h,ok,round(v/2**52,8),round(float(rep[-1]),8),f.count(1),f.count(2),flush=True)
    np.save(f'tr{j}-{h[1]}',y)
    if ok:Path(f'done{j}-{h[1]}').write_bytes(x)
def setup():
    test.lib=ct.CDLL('./bonus.so');test.lib.warm.argtypes=[ct.c_void_p]*5;test.lib.warm.restype=ct.c_int
    test.lib.config_fast.argtypes=[ct.c_void_p];test.lib.config_fast.restype=None
    test.lib.init_warm.restype=None
    params=np.array([.025,.135,.42,.55,.048,0.,.005,.00024,.000055,24,1.,0.,1.,-1.,.000015,1.])
    test.lib.config_fast(params.ctypes.data);test.lib.init_warm()
    os.chdir('bonus');c.init();os.chdir('..')
    for lib in [c.lib,test.lib]:
        lib.setforbid.argtypes=[ct.c_void_p];lib.setforbid.restype=None
items=[(3,1,5),(12,20,40),(20,19,21),(21,41,54)]
if __name__=='__main__':
    setup()
    with mp.get_context('fork').Pool(8)as team:
        team.map(runone,[(*v,h)for v in items for h in [[500,1250,950,520,0],[0,900,1750,1450,450]]],chunksize=1)
