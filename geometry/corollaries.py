"""Small rational calculations for the geodesic triangulation argument."""
from fractions import Fraction as Q
import sys
from pathlib import Path
if not __debug__:raise SystemExit('assertions needed')
h=Q('.806');b=Q('.795');a=Q('.675')
def g2(u):return h*h*(1-u)/((1-h*h)*(1+u))
assert 2*h*h-1==Q('.299272') and 2*Q('.7915')-1==Q('.583')
assert h*h<a and h*h/(1+h*h)>g2(a)>0
assert 0<1-2*g2(b) and g2(a)>(1-2*g2(b))**2
for u in [a,b]:
    s=Q(1,2)+Q('1.16')*(Q('.76')-u)
    assert s>0 and s*s<g2(u)
assert Q('.255')+3*a==3*Q('.76')
print('PASS: rational angle and hull inequalities')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structure'/'valence'))
from check_degree import Valence,Q as F
v=Valence(Path('nine.json'))
assert v.d==9 and v.eq==0 and v.a==F(299,1000) and v.b==F(1583,2000)
v.prove(Path(sys.argv[1]).resolve())
