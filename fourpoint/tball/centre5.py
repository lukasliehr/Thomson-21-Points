# valley-floor centres for further local balls: the gradient lies in the span of the three softest modes of the Hessian at the point itself
from v2 import *
import tube2
import pickle; cp=pickle.load(open('copies.pkl','rb')); K=np.load('floor.npz')['K']; g=lambda X:(X@X.T)[I,J]
def data(X):
    t=(X@X.T)[I,J]; f1,f2,f3=tube2.fd(t); L=np.zeros((210,63)); nu=np.zeros(n); W=np.zeros((n,n)); W[I,J]=f1; W+=W.T
    for k,(i,j) in enumerate(zip(I,J)): L[k,3*i:3*i+3]=X[j]; L[k,3*j:3*j+3]=X[i]
    np.add.at(nu,I,f1*t); np.add.at(nu,J,f1*t); M=tube2.frames(X); H=M.T@((L.T*f2)@L+np.kron(W-np.diag(nu),np.eye(3)))@M; g_=M.T@(L.T@f1); rot=np.linalg.qr(M.T@np.array([np.cross(np.eye(3)[a],X).ravel() for a in range(3)]).T)[0]; Q=np.linalg.svd(rot.T)[2][3:].T; w,V=np.linalg.eigh(Q.T@H@Q); return M@Q@V,w,(Q@V).T@g_
for nm,y in (('V1',(0.16, 0, 0)),('V2',(0.16, 0, 0.08)),('V3',(0.12, 0.01, 0.1)),('V4',(0.08, 0.08, -0.12)),('V5',(0.16, 0.08, -0.16)),('V6',(0.08, 0.0, -0.1))):
    y=np.array(y,float); e,v=floor(y,(mono(y)@K)[0]); X=chart(np.r_[y,v])[0]
    for it in range(40):
        V,w,g_=data(X); st=-(V[:,3:]@(g_[3:]/w[3:])).reshape(21,3); X=X+st; X/=np.linalg.norm(X,axis=1)[:,None]
        if np.abs(g_[3:]).max()<1e-13: break
    fx=[p for p in perms if np.linalg.norm(g(X[p])-g(X))<.02]
    for it in range(60):
        Y=0
        for p in fx: u_,s_,v_=np.linalg.svd(X[p].T@X); Y=Y+X[p]@u_@v_
        X=Y/np.linalg.norm(Y,axis=1)[:,None]; V,w,g_=data(X); X=X-(V[:,3:]@(g_[3:]/w[3:])).reshape(21,3); X/=np.linalg.norm(X,axis=1)[:,None]
    V,w,g_=data(X); R=np.rint(X*1e15).astype(np.int64); np.savetxt(nm+'.txt',R,fmt='%d'); t=g(X); print(nm,'E-U %.6f'%(E(X)-167.6416224),'d(Z) %.4f'%dist(X,Z),'d(P) %.3f'%min(dist(X,P),dist(X,P[[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]])),'d(T copies)',sorted(round(dist(X,T),3) for T in cp['T'][:4])[:3],'half eigenvalues',np.round(w[:7]/2,3),'soft gradient',np.round(g_[:3],4),'stiff residual %.0e'%np.abs(g_[3:]).max(),'fixed by',[i for i,p in enumerate(perms) if np.linalg.norm(g(X[p])-t)<1e-6])
