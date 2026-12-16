"""The inequalities use closed bounds, so ties at the threshold are harmless."""
from pathlib import Path
import sys
from check_degree import Valence, Q
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
for name,d,t in [('d3440',3,440),('d8',8,430)]:
    obj = Valence(Path(__file__).with_name(name+'.json'))
    assert obj.d==d and obj.eq==0 and not obj.link
    assert obj.b>=Q(1583,2000) and obj.a==Q(t,1000)
    obj.prove(Path(sys.argv[1]).resolve())
