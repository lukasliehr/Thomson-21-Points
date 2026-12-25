from probe import *
for name in ['as_is','fixed']:
 os.environ['FITTER']=str(root/(name+'.so'))
 fit.setup()
 for i,n,h in [(212,0,1280),(213,1,2400),(213,0,2400)]:
  y=np.load(f'test/{i}-{n}-{h}.npy')
  d,b=assignment(3,i)if n==0 else prefix(i)[:2]
  z,r=fit.optimize(3,y,b,(0,0,0,0,-1))
  print(name,i,n,'score',r[0],'max difference',np.max(abs(z-y)),flush=True)
