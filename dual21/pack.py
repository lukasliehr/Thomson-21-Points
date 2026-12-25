"""Optional bundling of proposals, separate from verification."""
from campaign import *
import lzma
def pack(j):
    d,b=from_steps(j)
    values={}
    for s in canonical(d,b):
        tok=token(s)
        fn=base/'campaign'/str(j)/f'{tok}.json'
        values[tok]=json.loads(fn.read_text())
    obj=dict(case=j,record=d.row[:-1].decode(),digest=digest(b),trees=values)
    raw=lzma.compress(json.dumps(obj,separators=(',',':')).encode(),preset=5)
    (base/f'case{j}.xz').write_bytes(raw)
    (base/f'prefix{j}.json').write_text(json.dumps({str(j):b}))
    print(j,len(raw),digest(b))
if __name__=='__main__':
    for j in map(int,sys.argv[1:]):pack(j)
