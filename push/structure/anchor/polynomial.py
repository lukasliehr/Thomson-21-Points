"""Form exact polynomial P=2^52 (r s t)^3 * global unmarked slack.
Chord lengths R=1.3225 + .6775*x with x in [-1,1], which covers all
admissible lengths [sqrt(.417),2]."""
import sys,time,json
from fractions import Fraction
from flint import fmpq as Q,fmpq_mpoly_ctx as ctx
from rounding import verify,D
def form(d):
    x,y,z=ctx.get(("x","y","z")).gens()
    R=[Q(529,400)+Q(271,400)*v for v in (x,y,z)]
    T=[1-r*r/2 for r in R]
    K=d['K'];N=d['N'];H=d['H'];J=len(d['leg'])
    h=Q(1,N-2)
    B=[]
    for t in T:
        u=(4000*t+417)/3583
        # (2t+1-.7915)/1.7915
        b=[1,u]
        for k in range(2,K+1):b.append(2*u*b[-1]-b[-2])
        B.append(b)
    P=(R[0]*R[1]*R[2])**3
    F=-(d['bound']+d['tau'])*P
    roots=[(0,1,2),(1,2,0),(2,0,1)]
    for i,j,l in roots:
        a,b,c=T[i],T[j],T[l]
        # All pair terms are split between N-2 triples.
        F+=h*D*R[i]**2*(R[j]*R[l])**3
        fl=sum(q*t for q,t in zip(d['force'],B[i]))
        fx=sum(q*t for q,t in zip(d['force'],B[j]))
        F-=(R[j]*R[l])**3*(2*h*(1-a*a)*fl+(c-a*b)*fx)
        F-=(R[i]*R[l])**3*(c-a*b)*fl
        L=[1,a]
        for k in range(2,J+1):L.append(((2*k-1)*a*L[-1]-(k-1)*L[-2])/k)
        F-=P*sum(q*(2*h*t+2*h/(N-1)) for q,t in zip(d['leg'],L[1:]))
        rho=(1-a*a)*(1-b*b)
        C=[1,c-a*b]
        for k in range(2,K+1):C.append(2*C[1]*C[-1]-rho*C[-2])
        Q0=0
        for k in range(K+1):
            n=K+1-k
            G=d['blocks'][k]
            V=[sum(B[i][u]*G[u][v] for u in range(n)) for v in range(n)]
            Q0+=C[k]*sum(V[u]*B[j][u] for u in range(n))
            Q0+=h*(1-a*a)**k*sum(V[u]*B[i][u] for u in range(n))
        F-=2*P*Q0
    return F
def run(fn,path="poly.txt"):
    d=json.load(open(fn),parse_float=Fraction)
    verify(d)
    f=form(d)
    print(f.degrees(),f.total_degree(),len(f),flush=True)
    total=0;worst=0
    with open(path,"w") as out:
        print(len(f),file=out)
        for (i,j,k),q in f.to_dict().items():
            c=int(q.p)//int(q.q)
            print(i,j,k,c,file=out)
            total+=abs(c);worst=max(worst,abs(c))
    print("l1",total,"max",worst,"physical l1",total/D,flush=True)
if __name__=="__main__":run(*sys.argv[1:])
