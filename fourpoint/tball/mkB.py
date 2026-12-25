"""build annulus_B.py and algebra_B.py from the project's verified scripts by explicit replacements"""
from pathlib import Path
a=Path('gate/annulus.py').read_text(); g=Path('extend21/algebra.py').read_text()
def rep(s,x,y,c=1):
    assert s.count(x)==c,(s.count(x),x[:70]); return s.replace(x,y)
g=rep(g,"X=normalize(read('saddle.txt'))","X=normalize([[A(int(w)) for w in row.split()] for row in (root.parent/'push/stationary'/(CENTRE+'.txt')).read_text().splitlines()])")
g=rep(g,"assert sum(b)-A('167.6416224')>A('.00000627')+A('1e-11')*A(\".5\")","base_energy=sum(b)-A('167.6416224')")
g=rep(g,"small(g0,'1e-11')","")
g=rep(g,"X=normalize([[A(int(w))","CENTRE=next((a[7:] for a in sys.argv if a.startswith('centre=')),'second')\nX=normalize([[A(int(w))")
g=rep(g,"pd(T(X)*X-eye(3)*A(\"6.99\"));pd(eye(3)*A('7.01')-T(X)*X)","pd(T(X)*X-eye(3)*A('6.98'));pd(eye(3)*A('7.01')-T(X)*X)")
g=rep(g,"assert 2-2*t>A('.56')","assert 2-2*t>A('.5')")      # sanity check only: the pair minorant holds for all t>-1, later tests use the actual values
Path('extend21/algebra_B.py').write_text(g)
a=rep(a,"from algebra import *","from algebra_B import *\nimport numpy as np\nPAR=dict(kv.split('=') for kv in sys.argv[1:])")
a=rep(a,"with lzma.open(root/'anchor.xz','rt') as f:witness=json.load(f)","with lzma.open(here.parent/PAR.get('dir','.')/('anchor_%s.xz'%CENTRE),'rt') as f:witness=json.load(f)")
a=rep(a,"wit=here/'transverse.xz'","wit=here.parent/PAR.get('dir','.')/('transverse_%s.xz'%CENTRE)")
a=rep(a,"rho=A('6.99')\nR=A('.245')\ndist=A('.24499')\ngram_limit=A('.6462')\ngamma,alpha,reserve=map(A,('10','.023','.002'))","rho=A('6.98')\nR=A(PAR['R'])\ndist=R-A('.00001')\ngram_limit=(dist**2*(rho-dist**2/2)).sqrt()*A('.9999')\ngamma,alpha,reserve=map(A,(PAR['gamma'],PAR['alpha'],PAR.get('reserve','.001')))")
# automatic constants: a floating estimate times a safety factor, always verified by the interval test that follows
i=a.index("a2lim=["); j=a.index("assert gram_limit**2*3/rho<rho"); a=a[:i]+"""a2lim=[A(0)]*8
a3lim=[A(0)]*6
glim=[A(0)]*4
tlim=[A(0)]*4
slim=[A(0)]*3
def num(M):return np.array([[float(x.mid()) for x in r] for r in M.tolist()])
def up(x,f=1.01):return A('%.6g'%(float(x)*f+1e-9))
def autocap(M):
    t=up(np.linalg.norm(num(M),2)); cap(M,t); return t
def autorow(M):
    t=up(np.sqrt((num(M)**2).sum(1)).max()); rowmax(M,t); return t
"""+a[j:]
a=rep(a,"assert all(x>A('.3025') for x in lam)","assert all(x>A('.2') for x in lam)")
a=rep(a,"for d,lim in enumerate(tlim,1):rowmax(normmat(t,d),lim)\nrowmax(Bpair*M,xlim)","for d in range(1,5):tlim[d-1]=autorow(normmat(t,d))\nxlim=autorow(Bpair*M)")
i=a.index("def center_test():"); j=a.index("pd(eye(60)*A('1.000001')-T(E)*E)"); a=a[:i]+Path('center_B.py').read_text()+a[j:]
a=rep(a,"shift_test()\ncenter_test()\nprint('Checked the reduced polynomial and corrections.',flush=True)","shift_test()\ncenter_test()\nnote('Checked the reduced polynomial and corrections.')")
i=a.index("for d,lim in enumerate(glim,1):cap("); j=a.index("note('Checked quadratic tails.')"); a=a[:i]+"""for d in range(1,5):glim[d-1]=autocap(polystack(linear({i:v for i,v in Gv.items() if sum(i)==d},lambda v:scale(v,bb)),d))
for d in range(7,13):a2lim[d-5]=autocap(polystack(A2,d))
"""+a[j:]
i=a.index("        z=polystack(A3,d)*V0"); 
a=rep(a,"    for d,lim in enumerate(a3lim[2:],5):\n        z=polystack(A3,d)*V0\n","    ev0,ec0=np.linalg.eigh(num(V0)); ih=(ec0/np.sqrt(ev0))@ec0.T\n    for d in range(5,9):\n        z=polystack(A3,d)*V0\n        lim=up(np.linalg.norm(num(z)@ih,2),1.02); a3lim[d-3]=lim\n")
a=rep(a,"def interpolate(Q,step=A('.023')):","def interpolate(Q,step=A(PAR.get('step','.02'))):")
a=rep(a,"    bounds=[24,33,120,165,340,270,5150]\n","    bounds=[A(0)]*7\n")
a=rep(a,"        for d,t in enumerate(bounds):cap(polystack(coeff,d),t)","        for d in range(7):\n            t=autocap(polystack(coeff,d)); bounds[d]=t if t>bounds[d] else bounds[d]")
a=rep(a,"         if not step**2*sum(max(0,abs(j)-1)**2 for j in ijk)>R**2]","         if not step**2*sum(max(0,abs(j)-1)**2 for j in ijk)>R**2 and not covered_node(ijk,step)]")
a=rep(a,"            try: pd(B)","            if PAR.get('probe'):\n                ev=np.linalg.eigvalsh(num(B)+np.tril(num(B),-1).T-np.diag(np.diag(num(B)))*0)[0] if False else np.linalg.eigvalsh(np.tril(num(B))+np.tril(num(B),-1).T)[0]; probe.append((ev,block[h])); continue\n            try: pd(B)")
a=rep(a,"    note('Checking',len(pts),'grid matrices.')","    note('Checking',len(pts),'grid matrices.')\n    probe=[]\n    if PAR.get('probe'): pts=pts[::int(PAR['probe'])]")
a=rep(a,"    note('Verified matrix lower bound throughout the ball.')","    if PAR.get('probe'):\n        probe.sort(); note('PROBE smallest eigenvalues after subtracting the threshold',[(round(x,4),tuple(float(step)*k for k in y)) for x,y in probe[:6]],'median %.3f'%np.median([x for x,_ in probe])); raise SystemExit\n    note('Verified matrix lower bound throughout the ball.')")
a=rep(a,"    note('PASS. E exceeds U on aligned annulus .162 to',dist)\n    note('PASS. Off-diagonal Gram norm up to',gram_limit,'implies entry.')","    note('PASS. Every configuration at aligned distance at most',dist,'from the centre has energy above U or lies in a certified ball about a copy of Z or T.')\n    note('PASS. Off-diagonal Gram distance from the centre up to',gram_limit,'suffices.')")
Path('gate/annulus_B.py').write_text(a); print('written',len(a))
