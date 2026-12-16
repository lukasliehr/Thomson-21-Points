"""Four triple classes and two types of roots. Exact recheck using the N16
degree-24 Bernstein kernel. No floating point input or solver is used.
"""
from pathlib import Path
import sys,json,math
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'counts'/'ref'))
from check_cross import eval_cheb, positive, sqrt_outer
from check import X,Y,Z,one,Q,gram,cheb,leg,test_box
if not __debug__: raise RuntimeError('Assertions must be enabled')
def rational(x):
    x=Fraction(x)
    return Q(x.numerator,x.denominator)
def show(q):return int(q.numerator)/int(q.denominator)
class Valence:
    def __init__(self,path):
        data=json.loads(Path(path).read_text()); self.n=n=data['n']; self.d=d=data['d']
        assert n ==21 and d in (3,8,9)
        self.link=data.get('link')
        assert bool(self.link)==(d in (4,5,6))
        if self.link:
            assert n==21 and data['exact']==1
            self.max_tri,self.charge=self.link
            self.charge=Q(self.charge,2**data['scale'])
            assert self.max_tri in range(d) and self.charge>=0
        self.eq=eq=data['exact']
        assert eq in (0,1)
        self.a=a=rational(data['theta']); self.b=b=rational(data['cap'])
        assert -1<a<b<1
        self.bounds=[(a if eq or d in (8,9) else Q(-1),b),(Q(-1),a if eq or d==3 else b),(Q(-1),b)]
        self.count=[math.comb(d,2),d*(n-1-d),math.comb(n-1-d,2),math.comb(n-1,3)]
        assert sum(self.count)==math.comb(n,3)
        unit=2**data['scale']
        def frac(v):return Q(v,unit)
        self.C=list(map(frac,data['C']))
        assert len(self.C)==4
        self.F=[[gram(A,len(A),unit) for A in bank] for bank in data['F']]
        assert len(self.F)==2
        for bank in self.F:
            assert 1<=len(bank)<=13
            assert all(len(bank)-j<=len(M)<=2*(len(bank)-j) for j,M in enumerate(bank))
        self.Z=[gram(A,3,unit) for A in data['Z']]
        assert 1<=len(self.Z)<=24
        self.lin={key:list(map(frac,v)) for key,v in data['lin'].items()}
        assert all(1<=len(self.lin[k])<=23 for k in 'abhrosw')
        def approx(pair):
            c,e=pair
            assert e>=0 and 1<=len(c)<=25
            return list(map(frac,c)),frac(e)
        self.inv,self.err=approx(data['inverse'])
        assert len(self.inv)<=24
        self.rad=[approx(v) for v in data['radial']]
        assert len(self.rad)==3
        low=sqrt_outer(2-2*b,False)
        high=Fraction(2)
        w=1-X**2*Q(1,2); g=self.coord(w)
        q=eval_cheb(g,self.inv)
        positive(1-X**3*(q-self.err),low,high)
        positive(X**3*(q+self.err)-1,low,high)
        for k,st in enumerate(('rw','ow','ss')):
            h,ep=self.rad[k]
            f=1-(1+w)*Q(1,2)*sum(eval_cheb(g,self.lin[s]) for s in st)
            positive(f-X*(eval_cheb(g,h)-ep),low,high)
    def coord(self,t):
        return (2*t+1-self.b)*Q(1)/(1+self.b)
    def z(self,i,j,u):
        return sum(B[i][j]*p+(B[i][i]+B[j][j])*Q(1,2*(self.n-1))
            for B,p in zip(self.Z,leg(u,len(self.Z))[1:]))
    def angular(self,pole,u,v,w,flag_u,flag_v):
        a=w-u*v; b=(1-u*u)*(1-v*v)
        Qk=[one,a]
        g=self.F[0 if pole else 1]
        l,r=cheb(self.coord(u),len(g)),cheb(self.coord(v),len(g))
        out=0
        for k,B in enumerate(g):
            if k>=2:Qk.append(2*a*Qk[-1]-b*Qk[-2])
            d=len(g)-k
            h=len(B)-d
            U=l[:d]+[f*flag_u for f in l[:h]]
            V=r[:d]+[f*flag_v for f in r[:h]]
            out+=Qk[k]*sum(c*sum(x*y for x,y in zip(row,V)) for row,c in zip(B,U))
        return out
    def polynomial(self,p,side=None):
        n=self.n; k=[(0,0,2),(0,1,2),(1,1,2),(2,2,2)][p]
        variables=(X,Y,Z)
        u=[lo+(hi-lo)*w for (lo,hi),w in zip([self.bounds[t] for t in k],variables)]
        if side is not None:
            assert self.link and p==0
            lo,hi=(self.a,self.b) if side else (Q(-1),self.a)
            u[2]=lo+(hi-lo)*Z
        z=[self.coord(v) for v in u]
        if p==3:
            B=[Q(1,n-3)]*3
        else:
            B=[Q(1,n-2)]*2+[Q(0)]
        P=-self.C[p]
        if side is not None:
            P+=self.charge*(side-Q(self.max_tri,self.count[0]))
        for j,t in enumerate(k):
            h,ep=self.rad[t]
            P+=B[j]*(eval_cheb(z[j],h)-ep)
            if t==2:
                extra=eval_cheb(z[j],[Q(0)]+self.lin['h'])
                if p==3:
                    P-=B[j]*(extra+self.z(1,1,u[j]))
                else:
                    P+=extra+self.z(1,1,u[j])-self.z(k[0],k[1],u[j])
            else:
                extra=eval_cheb(2*variables[j]-1,[Q(0)]+self.lin['ab'[t]])
                c=(n-1-self.d-int(t==1)) if k[1-j]==0 else -(self.d-int(t==0))
                P-=B[j]*(c*extra+self.z(2,t,u[j]))
        for i,j,l in [(0,1,2),(0,2,1),(1,2,0)]:
            pole=(p!=3 and l==2)
            def feature(y):
                return int((k[y]==0) if pole else (k[y]!=2))
            P-=2*self.angular(pole,u[i],u[j],u[l],feature(i),feature(j))
            for r,s in [(i,j),(j,i)]:
                if B[r]:P-=B[r]*self.angular(pole,u[r],u[r],one,feature(r),feature(r))
                name=('r' if k[r]==0 else 'o') if pole else ('s' if k[r]==2 else 'w')
                lam=self.lin[name]
                P-=(u[l]-u[i]*u[j])*eval_cheb(z[r],lam)*eval_cheb(z[s],self.inv)
                P-=self.err*sum(map(abs,lam))
        a,b,c=u
        return P,1+2*a*b*c-a*a-b*b-c*c
    def prove(self,exe):
        v=sum(r*s for r,s in zip(self.C,self.count))
        print('N',self.n,'degree',self.d,'exact',self.eq,'threshold',self.a,'cap',self.b,'raw',show(v),flush=True)
        for p,m in enumerate(self.count):
            if not m: continue
            sides=(0,1) if self.link and p==0 else (None,)
            costs=[test_box([p],*self.polynomial(p,side),exe) for side in sides]
            loss=max(z[0] for z in costs)
            branches=sum(z[1] for z in costs)
            print('boxes',branches,'loss',show(loss*m),flush=True)
            v-=m*loss
        U=Q(167641622410,10**9)
        print('verified lower bound',show(v),'margin',show(v-U))
        assert v>U
        if self.link:
            print('PASS degree',self.d,'requires at least',self.max_tri+1,'incident triangles, margin >=',int((v-U)*10**9),'x 10^-9')
            return
        print('PASS degree',('=' if self.eq else ('<=' if self.d==3 else '>=')),self.d,'excluded, margin >=',int((v-U)*10**9),'x 10^-9')
if __name__=='__main__':
    for p in sys.argv[2:]: Valence(p).prove(Path(sys.argv[1]).resolve())
