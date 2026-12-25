# relabelled copies of P, Z, T reachable by the swaps, and which of them (or their neighbourhoods) meet the box D (exploration)
from w1 import *
G8=[tuple(map(int,p)) for p in perms]; S0=tuple(sig); mul=lambda a,b:tuple(a[b[i]] for i in range(21)); inv=lambda a:tuple(np.argsort(a).tolist())
sw=sorted({mul(mul(p,S0),inv(p)) for p in G8}); print('distinct swaps',len(sw))
# words in the swaps, modulo the 8-group acting on the optimum's symmetric saddle Z (Z is fixed by G8 up to rotation)
level={tuple(range(21)):0}; fr=[tuple(range(21))]
for d in range(1,4):
    nx=[]
    for w in fr:
        for s in sw:
            v=mul(w,s)
            if v not in level: level[v]=d; nx.append(v)
    fr=nx
print('words',{d:sum(1 for v in level.values() if v==d) for d in range(4)})
seen={}; rows=[]
for w,d in level.items():
    # labelled copy: vertex i sits where Z has vertex w[i]
    X=Z[list(w)]; t=np.round(g(X),6); key=t.tobytes()
    if key in seen: continue
    seen[key]=1; dz=dist(X,Z)
    if dz<1.3: ex=max((lo-g(X)).max(),(g(X)-hi).max()); rows.append((dz,d,ex,w))
rows.sort(); print('copies of Z within 1.3:',[(round(a,3),'word %d'%d,'outside D by %.3f'%max(e,0)) for a,d,e,w in rows][:40])
import pickle as pk; pk.dump([(a,d,e,w) for a,d,e,w in rows],open('zcopies.pkl','wb')); pk.dump(dict(sw=sw),open('swaps.pkl','wb'))
if len(sys.argv)>1:
    Ts=[coords(X) for X in cp['T'][:4]]; N=np.zeros((len(norm),210))
    for r,(a,b) in enumerate(norm): N[r,a]=1; N[r,b]=-1
    for e,th in (((8,14),.52),((6,15),.52),((8,14),.46),((6,15),.46)):
        l,h=lo.copy(),hi.copy(); h[slot[e]]=th; r=mini(N,10,[np.zeros(39)]+Ts,box=(l,h)); X=chart(r[0][1])[0]; t=g(X)
        near=sorted((dist(X,Z[list(w)]),d,w) for a,d,ex,w in rows)[:2]; print(e,th,'E-E* %.5f'%r[0][0],'y',np.round(r[0][1][:3],2),'nearest Z copies',[(round(a,3),'word',d,'dist from Z %.2f'%dist(Z[list(w)],Z)) for a,d,w in near],'broken',[(int(I[k]),int(J[k]),round(t[k],2)) for k in C_ if t[k]<.56],'formed',[(int(I[k]),int(J[k]),round(t[k],2)) for k in range(210) if k not in C_ and t[k]>.5])
