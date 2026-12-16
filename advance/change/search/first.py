from test import *
import test
def trial(item):
    j,e=item
    row=rows[j]; idx=full.index(row)
    start=time.process_time()
    test.lib.setprice(0,0,1);c.lib.setprice(0,0,1)
    y=np.load(f'../difficult/ref/{idx:03d}.npy')[-1].copy()
    y[988]=0
    fixed=np.zeros(57,'i4');fixed[e]=2
    steps=np.array([340,310,0,0,0],'i4');rep=np.zeros(6)
    test.lib.warm(ct.create_string_buffer(row),steps.ctypes.data,y.ctypes.data,fixed.ctypes.data,rep.ctypes.data)
    y[988]=0
    x=vector(y)
    vc=c.assess(row,x,b'')
    fixed=fixed.tolist();ok,val,d=run(c.faces(row),[vc],fixed)
    if ok:Path(f'quick/{j:02d}-{e:02d}').write_bytes(x)
    print(j,e,ok,round(val/2**52,6),round(float(rep[-1]),6),round(time.process_time()-start,2),flush=True)
if __name__=='__main__':
    init();Path('quick').mkdir(exist_ok=True)
    with mp.get_context('fork').Pool(10)as pool:pool.map(trial,[(j,e)for e in [0,6,9,13,16,19,21,24,27,30,34,41,46,54]for j in [8,4,0,24]],chunksize=1)
