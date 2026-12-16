"""Combine integer graph restrictions with the N=21 exact energy estimates."""
from pathlib import Path
import sys
from verify import Face, Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root = Path(__file__).parent
exe = Path(sys.argv[1]).resolve()

def checked(name, threshold, micros, weighted):
    obj = Face(root / (name + '.json'))
    assert obj.n == 21 and not obj.factors
    assert obj.box[0] == (Q(-1),Q(threshold,1000))
    assert obj.box[1][0] == obj.box[0][1] and obj.box[1][1] >= Q(1583,2000)
    print("Checking", name, "at", obj.box[0][1], flush=True)
    return obj.checked(exe, Q(micros,10**6), weighted)

def affine(cut, m, H, V):
    a,b,c,d=cut
    return a*m + b*H + c*V >= d

def h_limit(name,threshold,micros):
    cut=checked(name,threshold,micros,False)
    # m<=210 and 0<=V<=21*105 follow from simplicity alone.
    assert cut[1]<0
    assert all(not affine(cut,m,2,v) for m in (0,210) for v in (0,2205))
    print("PASS H <= 1 at", threshold)

def m_limit(name,threshold,micros):
    cut=checked(name,threshold,micros,True)
    # d=4..7 gives 0<=V<=21. For m<=49 we have H>=76-98=-22.
    assert all(not affine(cut,m,h,v) for m in (0,49) for h in (-22,1) for v in (0,21))
    print("PASS m >= 50 at", threshold)

h_limit("H440",440,10)
m_limit("m440",440,3)
vcut=checked("v440",440,2,True)
# m<=73 by d<=7, H>=-70 since T>=0.
assert vcut[2]<0
assert all(not affine(vcut,m,h,9) for m in (50,73) for h in (-70,1))
print("PASS V <= 8 at 440")

if '--aux' in sys.argv:
    h_limit("H43",430,2)
    m_limit("m43",430,2)
    h_limit("H455",455,8)
    cut=checked("m455",455,4,True)
    # At .455 the upper degree is seven, hence V <= 21*15 = 315.
    assert all(not affine(cut,m,h,v) for m in (0,48) for h in (-20,1) for v in (0,315))
    print("PASS m >= 49 at 455")

# H>=0 follows from the sphere map. All 4-cliques are empty crossings.
from crossed import check as crossed_check, geometry, feasible
geometry()
cut=crossed_check(root/'m2q.json',exe,3)
assert all(not feasible(cut, m, h, v, q)
           for m in range(50,74) for h in (0,1) for v in (0,8)
           for q in range(m//2+1) if m-2*q<50)
print("PASS m - 2q >= 50")
cut=crossed_check(root/'Hq.json',exe,4)
assert all(not feasible(cut, m, h, v, q)
           for m in range(50,74) for h in (0,1) for v in (0,8)
           for q in range(m//2+1) if h+q>5)
print("PASS H + q <= 5")
if '--aux' in sys.argv:
    cut=crossed_check(root/'m3q.json',exe,2)
    assert all(not feasible(cut, m, h, v, q)
               for m in range(50,74) for h in (0,1) for v in (0,8)
               for q in range(6) if m-3*q<47)
    print("PASS m - 3q >= 47")
