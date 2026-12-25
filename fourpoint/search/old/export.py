"""exact certificate from a saved symmetric three-point run of cell.py: export.py NAME [bits]"""
from cell import *
name=sys.argv[1]; bits=int(sys.argv[2]) if len(sys.argv)>2 else 48
cfg=json.loads(Path(name+'.json').read_text()); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); z=np.load(name+'.npy'); print('float bound - E*',f.f0-z@f.b-E0,'dual residual',np.linalg.norm(f.A.T@z-f.c),flush=True)
t=time.time(); v=tocert(cfg,m,f,z,Path(name+'.cert.json.gz'),bits=bits); print('verified lower bound minus U: %.9f'%(float(v)-U),'seconds %.0f'%(time.time()-t))
