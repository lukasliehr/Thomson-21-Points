"""Exact scalar comparisons used in the completion lemma."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Enable assertions")
h=Q('.806');b=Q('.795');a=Q('.44');s2=(1+a)/2
assert 0<b<h and h*h<s2
# For z on a rim edge, d(y,z)+d(z,p)>acos(h) if y misses the
# corners and p is outside. Compare cosines by squaring.
assert (s2-b*b)*(s2-h*h)>h*h*(b-s2)**2 and b>s2
assert (s2-b*b)*(1-h*h)>h*h*(1-b)**2
assert a>0 and (4*a+1)**2>5
assert b<1 and a+b<1+a
print('PASS: exterior separation and completion constants')
