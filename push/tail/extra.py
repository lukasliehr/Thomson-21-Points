"""Dyadic lower nodal costs for weak-edge Delaunay multipliers."""
from tables import *
def write_extra(n):
    v=intervals(n,18)
    L=math.lcm(*[t.denominator for t,h,z in v])
    g=[int(L*t)for t,h,z in v]
    assert all(t*L==u for (t,h,z),u in zip(v,g))
    # Integer D, R, J are scaled by L^3, L, L^2.
    def det(x,y,z):
        return L**3+2*x*y*z-L*(x*x+y*y+z*z)
    err=np.zeros(n**3,dtype='i4')
    slab=[i for i in range(n-1)if g[i]<g[i+1]]
    # Whole strong faces have identically zero cost.
    for ijk in itertools.combinations_with_replacement(slab,3):
        i,j,k=ijk
        if not v[i][2]:break
        x,y,z=g[i],g[j],g[k]
        a,b,c=g[i+1],g[j+1],g[k+1]
        D=min(det(*args) for args in itertools.product((x,a),(y,b),(z,c)))
        assert D>0
        # For any weak edge R <= b+c-L-x. In each variable |D'| <= 2J / L^2.
        J=max(L*c-x*y,b*c-L*x)
        R=max(0,b+c-L-x)
        h=(a-x)**2+(b-y)**2+(c-z)**2
        # Sum of pure interpolation errors at most:
        # P*h/8 * [(2J+R*L)*sqrt(L)/D^(3/2) + 3 R J^2 sqrt(L)/D^(5/2)].
        # Check scaling directly against physical variables.
        num=P*h*((2*J+R*L)*D+3*R*J*J)*L
        den=8*D*D*math.isqrt(L*D)
        loss=-(-num//den)
        assert 0<=loss<P*2
        for r,s,t in set(itertools.permutations(ijk)):
            I=(r*n+s)*n+t
            for u in (I,I+n,I+n*n,I+n*n+n):
                for w in (u,u+1):
                    if err[w]<loss:err[w]=loss
    out=np.zeros((n*n*n,6),dtype='i4')
    mesh=np.arange(n**3).reshape((n,n,n))
    for i,x in enumerate(g):
        if not v[i][2]:continue
        for j,y in enumerate(g):
            for k,z in enumerate(g[:j+1]):
                r=y+z-L-x; d=det(x,y,z)
                lo=math.isqrt(P**2*r*r*L//d)
                lo=lo if r>=0 else -lo-1
                for a,b in [(j,k),(k,j)]:
                    for m,idx in enumerate([mesh[i,a,b],mesh[b,i,a],mesh[a,b,i]]):
                        h=lo-int(err[idx])
                        assert abs(h)<4*P
                        out[idx,m]=h
    for i,x in enumerate(g):
        if v[i][2]:continue
        for j,y in enumerate(g):
            for k,z in enumerate(g):
                lo=(y+z-L-x)*P//L
                assert abs(lo)<4*P
                out[mesh[i,j,k],3]=lo
                out[mesh[k,i,j],4]=lo
                out[mesh[j,k,i],5]=lo
    print('PASS extra nodes',n,'L',L,'max loss',int(err.max()),'range',out.min(),out.max(),flush=True)
    out.tofile(f'extra{n}.bin')
if __name__=='__main__': write_extra(int(sys.argv[1]))
