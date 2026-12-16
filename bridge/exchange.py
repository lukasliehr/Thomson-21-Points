"""Corollary of the anchor inequality. Verify the extra D4 symmetry inputs."""
from check import A,Mat,T,ctx,norm2,raw,data,features,directions
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=420
P=data('reference.txt')
Z=data('saddle.txt')
n=21
gens=[
    ((0,5,2,9,18,1,6,20,10,3,8,19,14,13,12,15,16,17,4,11,7),(-1,2)),
    ((2,1,0,4,3,5,16,7,19,18,11,10,12,15,14,13,6,17,9,8,20),(1,-2)),
    ((1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6),(2,1))]
def sign(i):return 1 if i>0 else -1
def mul(g,h):
    p,a=g
    q,b=h
    return tuple(p[i] for i in q),tuple(sign(j)*a[abs(j)-1] for j in b)
identity=(tuple(range(n)),(1,2))
group={identity}
for g in gens:
    assert mul(g,g)==identity
for _ in range(8):
    group|={mul(g,h) for g in group for h in gens}
assert len(group)==len(set(a for p,a in group))==8
assert all(mul(g,h) in group for g in group for h in group)
for (p,a),v in zip(gens,[directions[1],directions[2],directions[0]]):
    assert {tuple(sorted((p[i],p[j]))):-h for (i,j),h in v.items()}==v
def normalize(x):
    return [t/sum(t*t for t in x).sqrt() for t in x]
u=normalize([Z[1,k]-Z[5,k] for k in range(3)])
w=[Z[0,k]-Z[2,k] for k in range(3)]
v=normalize([t-s*sum(x*y for x,y in zip(w,u)) for t,s in zip(w,u)])
r=[u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3)]
F=Mat([u,v,r])
X=Z*T(F)
Y=Mat(n,3)
for p,a in group:
    Y+=Mat([[sign(h)*X[i,abs(h)-1] for h in a+(3,)] for i in p])
B=Mat([normalize(row) for row in Y.tolist()])*F
assert norm2(B-Z)<A('1e-22')
assert norm2(B*T(B)-Z*T(Z))<A('1e-20')
def energy(X):return sum(raw(X)[4])
excess=energy(Z)-energy(P)
assert abs(energy(B)-energy(Z))<A('1e-22')
assert max(abs(t) for t in features(Z))<A('1e-12')
assert norm2(raw(Z)[5])<A('1e-24')
assert A('.22')-A('6.4')*A('.16')**2>A('.056')
# .056 r^2 - 1e-12 r - .55e-24
assert A('1e-24')/(4*A('.056'))+A('.55e-24')<A('6e-24')
assert A('.056')*A('1e-20')-A('1e-22')-A('.55e-24')>A('1e-22')
lower=(excess*A('1e21')).floor().unique_fmpz()
assert lower is not None
assert A(lower)/A('1e21')<excess-A('6e-24')
assert excess+A('1e-22')<A(lower+1)/A('1e21')
print('Group order',len(group),'energy excess over P, floor x10^21',lower)
print('PASS: with the bridge inequality, distance to Z < 1e-10')
# The same positive quadratic form survives at the exact stationary point.
from check import eye,pd,scale,pairs
ctx.prec=152
X=Mat(n,3,[x+A(0,'1e-10') for x in Z.entries()])
U,W,stress,L,b,g=raw(X)
J=eye(63)-T(U)*U
M=Mat([[q.get(pair,0) for pair in pairs] for q in directions])
penL=T(M)*scale(M*L,[A('.55')/h for h in (2,4,4)])
G=stress+T(L)*(scale(L,[A('1.5')*z**5 for z in b])+penL)
assert norm2(G)<A('1e6')
assert all(v<2 for v in b)
D=J*G*J+T(U)*U*20+T(W)*W*10-eye(63)*A('.1')
pd(D)
assert A('.1')-A('1e6')*A('2e-10')-A('1e4')*A('4e-20')>0
print('PASS: strict local growth on M=0 about the exact stationary point')
