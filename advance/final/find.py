from templates import *
def gen(a):
    yield [],a
    for m,b in flips(a):
        yield [m],b
        for n,c in flips(b):
            if m[:2]!=n[2:]:yield [m,n],c
def index(a):
    d={}
    for path,b in gen(a):
        s=sig(b)
        if s not in d:d[s]=[]
        d[s].append((path,b))
    return d
Q=[index(a)for a in pending]
keys=set(Q[0])
for m in Q:keys&=m.keys()
print('Short path signatures in all',len(keys))
for s in sorted(keys):
    for path,a in Q[0][s]:
        tt=[]
        for i,m in enumerate(Q):
            match=next(((b,p) for b,c in m[s] for p in cl.maps(a,c)),None)
            if match is None:break
            tt.append(match)
        if len(tt)==len(Q):
            print('FOUND',path)
            Path('common.json').write_text(json.dumps((path,tt)))
            raise SystemExit
print('no single two-flip center found')
