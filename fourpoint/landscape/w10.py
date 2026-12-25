# which relabelled copies lie in cell B(tau) = {t02>=tau, t0,15>=tau, t2,13>=tau, t15<=tau}? (exploration)
from w6 import *
import pickle as pk
from collections import Counter
sw=pk.load(open('swaps.pkl','rb'))['sw']; mul=lambda a,b:tuple(a[b[i]] for i in range(21)); G8=[tuple(map(int,p)) for p in perms]
W={tuple(range(21))}; 
for _ in range(3): W|={mul(w,s) for w in list(W) for s in sw}
print('labellings generated',len(W)); tau=float(sys.argv[1]); l,h=cell('B',tau); out=[]
for nm,X in (('P',P),('tauP',P[[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]]),('Z',Z),('T0',cp['T'][0])):
    best={}
    for w in W:
        t=g(X[list(w)]); ex=max((l-t).max(),(t-h).max(),0); d=dist(X[list(w)],Z)
        key=round(d,4)
        if ex<.12: best.setdefault((round(ex,3),key),[]).append(w)
    out+=[(ex,nm,d,len(v)) for (ex,d),v in best.items()]
out.sort(); print('copies violating the cell B(%.2f) box by less than .12:'%tau); print([(float(e),nm,'d(Z)=%.3f'%d,'x%d'%c) for e,nm,d,c in out[:14]])
r=run('none',0,20,l=l,h=h)
for e,c in r[:3]:
    t=tj(c)[0]; print('minimiser E-E* %.6f'%e,'y',np.round(c[:3],2),{str(k):round(float(t[slot[k]]),3) for k in ((0,2),(1,5),(0,15),(2,13),(1,14),(5,12),(6,7),(6,20),(7,16),(16,20),(11,13),(13,19),(8,14),(14,19),(6,15),(8,17),(10,17),(11,17),(17,19))})
