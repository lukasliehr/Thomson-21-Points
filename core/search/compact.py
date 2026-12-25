"""Explore the rounding budget on candidate 16-spoke witnesses."""
from pathlib import Path
import math,itertools,sys,lzma,gzip,json
from fractions import Fraction as Q
import multiprocessing as mp
here=Path(__file__).resolve().parents[1]
tree=here.parent
sys.path.insert(0,str(tree/'push/entry/search'))
sys.path.insert(0,str(tree/'push/entry'))
import check16,codec
from widen import widen
check16.use_gmpy2()
group=json.load(open(tree/'joint/events.json'))['permutations']
def run(job):
    name,power,bits=job
    root=here/'build'
    src=root/'search'/f'{name}.cert.json.gz'
    obj=json.load(gzip.open(src))
    data=codec.pack(obj,group,power*1.e-6,bits)
    path=root/f'{name}-{power}-{bits}'
    with lzma.open(path.with_suffix('.raw'),'wt',preset=3)as h:json.dump(data,h,separators=(',',':'))
    out=path.with_suffix('.xz')
    widen(path.with_suffix('.raw'),out,Q(1,10**10))
    c=codec.unpack(out)
    v=check16.as_fraction(check16.verify(c)['bound'])
    lam=check16.as_fraction(check16.penalty_form(c)[0])
    print(name,power,bits,out.stat().st_size,check16.dec_floor(v,18),math.sqrt((167.6416224-float(v))/float(lam)),flush=True)
if __name__=='__main__':
    jobs=[(n,t,b)for n in ['short8','final8']for t,b in [(19,29),(25,32)]]
    with mp.get_context('fork').Pool(4)as pool:pool.map(run,jobs,chunksize=1)
