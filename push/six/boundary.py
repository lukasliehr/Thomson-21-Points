"""Restrict trilinear interpolation weights by the shifted determinant."""
from tables import *
def write(n):
    v=intervals(n,18);r=1-HH
    h=[x-HH for x,_,_ in v]
    L=math.lcm(r.denominator,*[s.denominator for x,s,_ in v],*[x.denominator for x in h])
    a=[int(x*L)for x in h];s=[int(step*L)for _,step,_ in v];b=int(r*L)
    d=[]
    for i,j,k in itertools.product(range(n),repeat=3):
        tags=v[i][2]+v[j][2]+v[k][2]
        x,y,z=a[i],a[j],a[k]
        scaled=4*(b**3+2*x*y*z-b*(x*x+y*y+z*z))+b*(s[i]**2+s[j]**2+s[k]**2)
        d.append(1 if tags==0 else scaled)
    def idx(u):return u[0]*n*n+u[1]*n+u[2]
    allowed=np.zeros(n**3,dtype=np.int32)
    pairs={}
    for i,j,k in itertools.product(range(n),repeat=3):
        key=idx([i,j,k])
        if d[key]>=0:
            allowed[key]=1;continue
        Ls=[[y for y in range(x-1,x+2) if 0<=y<n and v[x][2]==v[y][2]] for x in (i,j,k)]
        for adj in itertools.product(*Ls):
            z=idx(adj)
            if d[z]<0:continue
            u=(-d[key]*65536)//(d[z]-d[key])
            if u<65536:
                pairs[key,z]=u;allowed[key]=2
    with open(f'bd{n}.bin','wb') as f:
        np.array([n,len(pairs)],dtype=np.int32).tofile(f)
        allowed.tofile(f)
        np.array([(i,j,u)for (i,j),u in pairs.items()],dtype=np.int32).tofile(f)
    print(n,len(pairs),np.bincount(allowed),flush=True)
if __name__=='__main__':write(int(sys.argv[1]))
