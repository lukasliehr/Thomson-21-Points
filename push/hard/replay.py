from certify import *
import lzma,sys
if not __debug__:raise SystemExit('enable assertions')
items=lzma.decompress(Path('cert.xz').read_bytes())
closed=set()
step=1+37+1458*4
assert len(items)%step==0
for i in range(0,len(items),step):
    j=items[i]
    assert 0<=j<36 and j not in closed and data[j].tobytes()==items[i+1:i+38]
    x=np.frombuffer(items[i+38:i+step],dtype='<i4')
    bound=check(j,x)
    assert bound>0
    print('record',j,'strict margin (2^-54 units)',bound)
    closed.add(j)
left=[i for i in range(36) if i not in closed]
assert 14 in left
assert Path('left.g6').read_bytes()==data[left].tobytes()
print('PASS',len(closed),'of 36 excluded. Remaining indices',left)
