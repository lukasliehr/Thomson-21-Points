"""A small integer proof of the strict energy ceiling used by every graph comparison."""
from math import isqrt
from itertools import combinations
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
p=Path(__file__).resolve().parents[1]/'local/reference.txt'
rows=[list(map(int,t.split()))for t in p.read_text().splitlines()]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
assert len(rows)==21 and all(len(r)==3 and dot(r,r)>0 for r in rows)
k=10**36
E=0
for x,y in combinations(rows,2):
    a=dot(x,y);b=isqrt(dot(x,x)*dot(y,y))
    if a<0:b+=1
    assert b>a
    E+=isqrt((k*k*b)//(2*b-2*a))+1
assert 10**7*E<1676416224*k
print('PASS normalized trial energy strictly below %d/%d < 167.6416224'%(E,k))
