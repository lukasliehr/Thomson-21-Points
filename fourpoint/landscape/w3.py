# compare relabelling normalisations: minimum energy with a broken spoke, and minimum energy at soft distance >= R (exploration)
from w1 import *
def rows_of(pl,mi):
    out=set()
    for p in perms: out.add((tuple(sorted(im(e,p) for e in pl)),tuple(sorted(im(e,p) for e in mi))))
    A=np.zeros((len(out),210))
    for r,(a,b) in enumerate(sorted(out)):
        for k in a: A[r,k]+=1
        for k in b: A[r,k]-=1
    return A
NO={'three':rows_of([(0,15)],[(0,2)]),'sum3':rows_of([(0,15),(11,13),(13,19)],[(0,2),(6,7),(6,20)]),'pair':rows_of([(11,13),(13,19)],[(6,7),(6,20)]),'four':rows_of([(11,13)],[(6,20)]),'all':np.vstack((rows_of([(0,15)],[(0,2)]),rows_of([(11,13)],[(6,20)])))}
nm=sys.argv[1]; N=NO[nm]; Ts=[coords(X) for X in cp['T'][:4]]; Zs=[coords(X)*.8 for X in cp['Z'] if dist(X,Z)>.1]; st=[np.zeros(39)]+Ts+Zs; out=[]
for e,th in (((8,14),.52),((8,14),.46),((6,15),.54),((6,15),.48),((3,12),.58),((3,12),.50),((0,15),.50),((0,15),.45)):
    l,h=lo.copy(),hi.copy(); h[slot[e]]=th; r=mini(N,10,st,box=(l,h)); out.append('%s<=%.2f: %s'%(e,th,'%.5f (|y| %.2f)'%(r[0][0],np.linalg.norm(r[0][1][:3])) if r else 'none'))
print(nm,'rows',len(N),' | '.join(out),flush=True)
