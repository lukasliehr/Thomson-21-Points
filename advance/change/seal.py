"""Close the last four possible pentagon types after fixing forbidden omitted diagonals."""
from verify import *
from constrain import condition
import itertools
def check_one(item):
    j,e,k,D,payload,shrink=item
    row=rows[j]
    fixed,ban=condition(row,D['weak'],D['marked'],e,k)
    c.lib.setforbid((ct.c_int32*210)(*ban))
    assert len(payload)>0 and len(payload)%5336==0
    fs=c.faces(row)
    vectors=[payload[t:t+5336]for t in range(0,len(payload),5336)]
    costs=[c.assess(row,x,b'')for x in vectors]
    def proves(sub):
        f=fixed[:]
        ok,value,_=run(fs,[costs[t]for t in sub],f)
        return ok or f.count(2)>7
    subset=list(range(len(vectors)))
    assert proves(subset),(j,e,k)
    if shrink:
        for i in subset[:]:
            test=[v for v in subset if v!=i]
            if test and proves(test):subset=test
    print('PASS pentagon',j,e,k,'vectors',subset,flush=True)
    return bytes([j,e,k,len(subset)])+b''.join(vectors[i]for i in subset)
if __name__=='__main__':
    c.init()
    c.lib.setforbid.argtypes=[ct.c_void_p];c.lib.setforbid.restype=None
    data=json.loads((here/'allowed.json').read_text())
    left=json.loads((here/'holes.json').read_text())
    assert len(left)==4
    shrink='--thin'in sys.argv
    path=here/'four.xz'
    if not shrink:d=lzma.decompress(path.read_bytes());p=0
    jobs=[]
    for j,e,k in left:
        assert data[j]['index']==j
        if shrink:
            z=(here/('deep'+str(j))).read_bytes()
            if j==20:z+=(here/'last-1').read_bytes()
        else:
            assert list(d[p:p+3])==[j,e,k];n=d[p+3];p+=4
            z=d[p:p+n*5336];p+=n*5336
        jobs.append((j,e,k,data[j],z,shrink))
    if not shrink:assert p==len(d)
    with mp.get_context('fork').Pool(4)as pool:out=pool.map(check_one,jobs,chunksize=1)
    if shrink:path.write_bytes(lzma.compress(b''.join(out)))
    print('PASS no unmarked pentagon')
