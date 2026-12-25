# Known territory near the centre: relabelled copies of Z (radius .24499, gate/annulus.py) and of T (radius .23499, annulus_T.py), rotated to the centre.
def table(path): return normalize([[A(int(w)) for w in row.split()] for row in Path(path).read_text().splitlines()])
KNOWN=[('Z',table(base/'saddle.txt'),A('.24499'))]+([('T',table(root.parent/'push/stationary/second.txt'),A('.23499'))] if CENTRE!='second' else [])
def copies():
    from itertools import product as pr
    import json as js
    perms=js.loads((here.parent/'perms.json').read_text()); Xn=num(X); out=[]
    for name,ZT,rad in KNOWN:
        Zn=num(ZT); seen=[]
        for q in perms:
            C=Zn[q]; u_,s_,v_=np.linalg.svd(C.T@Xn); O=u_@v_; W_=C@O-Xn
            if np.linalg.norm(W_)<.46 and not any(np.linalg.norm(W_-w)<1e-6 for w in seen):
                seen.append(W_)
                # an exactly orthogonal matrix is not needed: one Newton step in ball arithmetic, with a bound for the remaining defect
                Oa=Mat([[A(float(x)) for x in r] for r in O]); Oa=(Oa*3-Oa*T(Oa)*Oa)/2; defect=sum(x*x for x in (T(Oa)*Oa-eye(3)).entries()).sqrt(); assert defect<A('1e-25')
                Zq=Mat([[ZT[q[i],k] for k in range(3)] for i in range(n)])*Oa; out.append((name,Mat([[a] for r in (Zq-X).tolist() for a in r]),rad))
    return out
Kn=copies(); Zc=[w for _,w,_ in Kn]; Zr=[r for _,_,r in Kn]; note('certified balls near the centre',[(nm,round(float(sum(x*x for x in w.entries()).sqrt().mid()),4)) for nm,w,_ in Kn])
zsoft=[T(Y)*w for w in Zc]; zhard=[sum(x*x for x in (T(M)*w).entries()).sqrt() for w in Zc]; znorm=[sum(x*x for x in w.entries()) for w in Zc]
def covered(ylo,yhi,rmax2):
    """every configuration with soft coordinate in the box and |(y,x)|<=R lies in the ball about one copy of Z (all enclosures)"""
    ny=[a.union(b) for a,b in zip(ylo,yhi)]; y2=sum(v*v for v in ny); lo2=y2.lower() if y2.lower()>0 else A(0); x2=(R*R-lo2).upper()
    if x2<0: return True
    xm=A(x2).sqrt()
    for zs,zh,z2,zball in zip(zsoft,zhard,znorm,Zr):
        # |u|^2 <= (1.000001)(|y|^2+|x|^2) <= 1.000001 R^2 for u = Y y + M x ; <u,w> = y.zs + x.zh
        d2=R*R*A('1.000001')-2*sum(a*b for a,b in zip(ny,zs.entries()))+2*xm*zh+z2+A('1e-12')
        if d2<zball**2: return True
    return False
def covered_node(ijk,step):
    lo=[step*(k-1) for k in ijk]; hi=[step*(k+1) for k in ijk]; return covered(lo,hi,None)
def center_test():
    """Ed(y) + E(T) - U - |G(y)|^2/(4 alpha) > 0 on the part of the ball not covered by the copies of Z, by adaptive subdivision"""
    # E(Y)-E(X) = g0.u + (forms of degree two and higher), with u = pp(y) + Z z ; the linear part is not zero at a centre that is not stationary
    Gl=dict(G); zero=(0,0,0); lin=T(Z)*g0; Gl[zero]=Gl[zero]+lin if zero in Gl else lin
    Gm=asmat(Gl); GG=(T(Gm)*Gm).tolist(); Jc={k:v[0,0] for k,v in Ed.items()}
    for k,v in pp.items(): Jc[k]=Jc.get(k,A(0))+(T(g0)*v)[0,0]
    Jc[0,0,0]=Jc.get((0,0,0),A(0))+base_energy
    for i,x in enumerate(Gl):
        for j,y in enumerate(Gl):
            k=plus(x,y); Jc[k]=Jc.get(k,A(0))-GG[i][j]/(4*alpha)
    N=max(map(sum,Jc)); c=np.zeros((N+1,)*3); err=0.
    for k,v in Jc.items(): c[k]=float(v.mid()); err+=float(((v-A(c[k]))*R**sum(k)).abs_upper())*1.001      # |y^k|<=R^|k| on the ball
    deg=np.add.outer(np.add.outer(np.arange(N+1),np.arange(N+1)),np.arange(N+1)); ab=np.abs(c); r=float(R); size=1+float((ab*(2*r)**deg).sum()); eps=err+1e-11*size          # rounding allowance for the double precision evaluation
    note('base polynomial of degree',N,'coefficient error %.1e, rounding allowance %.1e'%(err,1e-11*size)); assert err<1e-9
    binom=np.array([[comb(a,b) if a>=b else 0 for a in range(N+1)] for b in range(N+1)],float); pw=np.array([[max(a-b,0) for a in range(N+1)] for b in range(N+1)])
    stack=[(np.array([a,b,d])*r/8,r/8) for a in range(-7,8,2) for b in range(-7,8,2) for d in range(-7,8,2)]; low_=1.; done=0; cov=0
    while stack:       # Taylor form at the midpoint; all other terms bounded by absolute values on the box
        m,h0_=stack.pop(); h=h0_*(1+1e-9)      # slightly enlarged boxes, so that rounding leaves no gaps
        if sum(max(0,abs(v)-h)**2 for v in m)>r*r*(1+1e-12): continue
        if covered([A(float(v))-A(h) for v in m],[A(float(v))+A(h) for v in m],None): cov+=1; continue
        q=np.einsum('ai,bj,ck,ijk->abc',*[binom*(float(v)**pw) for v in m],c,optimize=True); val=q[0,0,0]-((np.abs(q)*h**deg).sum()-abs(q[0,0,0]))*(1+1e-9)-eps
        if val>0: done+=1; low_=min(low_,val); continue
        assert h>1e-4,('base polynomial not positive',m,h,q[0,0,0])
        for a in (-.5,.5):
            for b in (-.5,.5):
                for d in (-.5,.5): stack.append((m+h0_*np.array([a,b,d]),h0_/2))
    note('base polynomial positive outside the certified balls: boxes',done,'covered',cov,'smallest lower bound %.2e'%low_)
def shift_test():
    """sup over |y|=1 of the homogeneous parts of the floor correction, by the Bernstein form of the squared norm in absolute coordinates"""
    for d in range(2,5):
        part={i:v for i,v in shift.items() if sum(i)==d}; K_=normmat(part,d); t=up(np.linalg.norm(num(K_),2)); cap(K_,t); slim[d-2]=t        # |sum c_g y^g| <= || normalised coefficient matrix || |y|^d
