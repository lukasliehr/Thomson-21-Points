"""Recover the old off-center proposals and use the newer center proposals."""
from probe import *
path=Path(os.environ.get('WEAK','weak'))/'2'
def leaf(file):
 return ['H',100,fit.vector(np.load(root/'test'/file)).tolist()]

def recover():
 Path('first').mkdir(exist_ok=True)
 d,b,q=prefix(213)
 def visit(p):
  if len(p)==len(q):
   if p=='1111':return leaf('213-1-2400.npy')
   return json.loads((path/('r'+p)).read_text())
  return ['B',*q[len(p)],visit(p+'0'),visit(p+'1')]
 for i,obj in [(212,leaf('212-0-1280.npy')),(213,visit(''))]:
  (root/'first'/f'3.{i}.json').write_text(json.dumps(obj,separators=(',',':')))
if __name__=='__main__':recover()
