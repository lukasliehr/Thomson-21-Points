"""Check the intermediate bytes, totals, subsequences and final 25-family identification."""
from pathlib import Path
import hashlib,sys
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
def check(path,n,h=None):
    raw=(base/path).read_bytes()
    assert len(raw)==37*n
    if h is not None:assert hashlib.sha256(raw).hexdigest()==h,path
    b=raw.splitlines(keepends=True)
    assert len(b)==n and all(len(r)==37 and r[0]==84 for r in b)
    return b
def walk(rows,steps):
    for name,n,digest in steps:
        kept=check(name,n,digest)
        it=iter(rows)
        assert all(r in it for r in kept),name
        print(name,len(rows),'->',len(kept))
        rows=kept
    return rows
hi=check('degrees/grouped.g6',237444,'6ac382dedd4e0e4697e6b50ac6b145a0a4db5512a802b0408411b4f3a89066e5')
lo=check('middle/base.g6',19511,'bdc9fe246d91390bb9610a5ff459a62daf8f5bf5fae3a06b14840e57deecab6e')
h=walk(hi,[
('middle/m1.g6',4751,'bf09719d70b1f86439fd4fbfe5ffd66524dd58d72175c7df397071e31f373be1'),
('middle/m2.g6',623,'6875bd3bccd69f21d51a7bc54b2d28961ce88a449973d7fdefee24e0f047bb95'),
('middle/m3.g6',205,'0cc36a885f88c25898112798b2f824a0c6633f55b890056da100de3cb7047726'),
('middle/m4.g6',84,'0b57ff7c9ad48aec1503b7f0d6989287789a7dc45d2db75655d22aece4aa1eea'),
('middle/m5.g6',79,'9505e98a9f55c0e0dcb5f19ff3e8a0f3508c74c127eeec76b28180664e17a819'),
('middle/high/open.g6',0,None)])
l=walk(lo,[
('middle/low0.g6',19430,'f8930a76dbd5c8732a987771fddbb451bf336dc13ca520ef3d8e3d3e65812016'),
('middle/low1.g6',2275,'e89407de1f216d512949abb889f768b7876ec1313d2c2938cc16164ec0188624'),
('middle/low2.g6',838,'86d74206e2e63f50e4f5f3c03156ff2214658cfb3b86984b0bb97caba321e9a1'),
('middle/low3.g6',409,'a4c8bd80a28cc7626e8045c114ddb8ca8d90136518e96f752a4a5f7a9d9f3361'),
('compact/open.g6',25,'618e865a6a41eef139fd992296f9b0c7746319c78c79273fc214b2790d3cb18f')])
assert len(set(hi+lo))==len(hi)+len(lo)
assert not h and l==check('difficult/six.g6',22)+check('difficult/one.g6',3)
print('PASS stream identity. This check by itself verifies no energy inequalities.')
