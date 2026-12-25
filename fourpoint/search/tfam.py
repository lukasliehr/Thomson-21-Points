from fam import *
T_=centres(); print('copies of T',{k:(round(float(np.linalg.norm(v-gZ)),3),{e:round(float(v[s2(*e)]),3) for e in ((0,2),(1,5),(6,7),(6,20),(7,16),(16,20),(11,17),(17,19),(8,17),(10,17))}) for k,v in T_.items()})
m=make(dict(fam='NNN',D=4,L=6,outZ=.6462,outT=[['0-2|0-15',.6196]])); lo,hi=m.lo,m.hi; rng=np.random.default_rng(0); n_=0
for tr in range(20000):
    Y=Z+rng.normal(size=Z.shape)*.03; Y/=np.linalg.norm(Y,axis=1)[:,None]; t=(Y@Y.T)[I,J]
    if (t<lo).any() or (t>hi).any(): continue
    x=m.real(Y); s_=m.A@x+m.b; print('delta_Z^2 %.6f model %.6f | delta_T^2 %.6f model %.6f'%(((t-gZ)**2).sum(),s_[m.cons[0]['off']]+.6462**2,((t-T_['0-2|0-15'])**2).sum(),s_[m.cons[1]['off']]+.6196**2)); n_+=1
    if n_>2: break
print('tested',n_)
