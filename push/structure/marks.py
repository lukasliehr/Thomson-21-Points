"""Sharp endpoints for the two contact diagonals of each marked quadrilateral."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("Enable assertions")
a=Q('.44');b=Q('.7915')
assert 3*(1-b) > 1-a
for H,c,p,small,large in [
 (0,'2.081','.7729','.5458','.6594'),
 (1,'1.696','.76725','.5345','.6353')]:
    C,P,S,L=map(Q,(c,p,small,large))
    assert 4*(P-a)**12>C*(b-a)**12
    assert 2*P-1 <= S
    assert 4*P*P <= (1+a)*(1+L)
    print("H",H,"crossing product (1+u)(1+v) <",4*P*P,
          "omitted diagonal <",S,"retained diagonal <",L)
