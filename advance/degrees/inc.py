"""Convert directed family table to an immutable C header."""
import sys,json,itertools
from pathlib import Path
assert __debug__
s=json.loads(Path(sys.argv[1]).read_text())
assert len(s)==1
p=s[0]
def vec(x):
    assert all(type(v)==int and abs(v)<=10**11 for v in x)
    return '{'+','.join(str(v)+'LL' for v in x)+'}'
faces=dict(zip(itertools.combinations_with_replacement(range(4,9),3),p['fs'],strict=True))
print('static const long long deg_base='+vec([p['base']])[1:-1]+';')
print('static const long long deg_vertex[5]='+vec(p['v'])+';')
print('static const long long deg_face[125]='+vec([faces[tuple(sorted(t))]for t in itertools.product(range(4,9),repeat=3)])+';')
