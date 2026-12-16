from pathlib import Path
import json
base=Path(__file__).resolve().parent
def mask(l):
    assert l==sorted(set(l)) and all(0<=i<57 for i in l)
    return sum(1<<i for i in l)
rows=(base.parent/'compact/open.g6').read_bytes().splitlines()
q=json.loads((base/'allowed.json').read_text())
assert len(rows)==len(q)==25
for i,(r,a)in enumerate(zip(rows,q)):
    assert a['index']==i and a['record'].encode()==r
    print(i,a['record'],mask(a['weak']),mask(a['marked']))
