from pathlib import Path
import numpy as np,ctypes as ct,os,sys,itertools,multiprocessing as mp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tail'))
import record
if not __debug__:raise SystemExit('enable asserts')
def init():
    global lib
    lib=ct.CDLL('./check.so')
    for f,name in [(lib.read_table,b'../tail/tab96-640.bin'),(lib.read_boundary,b'../tail/bd96.bin'),(lib.read_extra,b'../tail/extra96.bin')]:
        f.argtypes=[ct.c_char_p];f.restype=None;f(name)
    lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
    lib.export_table.argtypes=[ct.c_void_p];lib.export_table.restype=None
def graph(r):
    bits=''.join(format(t-63,'06b')for t in r[1:-1])
    edges=sorted((i,j)for j in range(21)for i in range(j) if bits[j*(j-1)//2+i]=='1')
    lookup={e:i for i,e in enumerate(edges)}
    fs=[]
    for i,j,k in itertools.combinations(range(21),3):
        q=[(j,k),(i,k),(i,j)]
        if all(e in lookup for e in q):fs.append([lookup[e] for e in q])
    assert len(edges)==57 and len(fs)==38
    return edges,fs
def assess(r,vec):
    c=np.empty((38,8),'i8')
    v=lib.proof(ct.create_string_buffer(r),ct.create_string_buffer(vec))
    assert v>-(1<<63)
    lib.export_table(c.ctypes.data)
    return int(v),c.tolist()
def reduce_bounds(fs,v,c,fixed):
    while True:
        delta=[[0,0] for i in range(57)]
        cost=v
        for row,ee in zip(c,fs):
            choices=[j for j in range(7)if all(not fixed[i] or fixed[i]==(1+((j>>k)&1)) for k,i in enumerate(ee))]
            if not choices:return True,0,delta
            m=min(row[j] for j in choices);cost+=m-min(row)
            for k,i in enumerate(ee):
                if not fixed[i]:
                    for a in range(2):
                        delta[i][a]+=min((row[j]-m for j in choices if (j>>k)&1==a),default=1<<100)
        if cost>0:return True,cost,delta
        changed=0
        for i,(l,h)in enumerate(delta):
            if cost+h>0:fixed[i]=1;changed+=1
            if cost+l>0:fixed[i]=2;changed+=1
            if min(cost+h,cost+l)>0:return True,cost,delta
        if not changed:return False,cost,delta
def train(j,r,fixed):
    record.scripts[j]='./opt';record.init(j)
    record.opt.fix.argtypes=[ct.c_void_p];record.opt.fix.restype=None
    a=np.array(fixed,'i');record.opt.fix(a.ctypes.data)
    s,t=record.suggest(r)
    return s[37:]
def fit(arg):
    i,r=arg;ee,fs=graph(r)
    fixed=[0]*57;data=[]
    for j in [5,6,6]:
        x=train(j,r,fixed)
        v,c=assess(r,x)
        ok,value,delta=reduce_bounds(fs,v,c,fixed)
        data.append((round(v/2**52,6),round(value/2**52,6),fixed.count(1),fixed.count(2),ok))
        if ok:break
    print(i,data,flush=True)
if __name__=='__main__':
    init()
    rows=Path('../order/pass10.g6').read_bytes().splitlines(keepends=True)
    with mp.get_context('fork').Pool(4) as team:team.map(fit,enumerate(rows[:6]))
