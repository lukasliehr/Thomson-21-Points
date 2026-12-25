"""Optional proposal and diagnosis builds for completely fixed contact hypotheses."""
from pathlib import Path
src=Path('../continuum/build/speed.cpp').read_text()
def repl(a,b):
 global src
 assert src.count(a)==1,a
 src=src.replace(a,b)
repl('out[j]=sqrt(max(j>=LT?.003:j>=OR && j<Q2?.0008:1.e-6,out[j]));','out[j]=sqrt(max(0.,out[j]));')
repl('out[i]/q:.002;','out[i]/q:0.;')
Path('as_is.cpp').write_text(src)
repl('price*(u[j].t>.44)','price*(u[j].t>.44000000001)')
Path('fixed.cpp').write_text(src)
repl('m.start(x);m.enter(x,1,1);','m.start(x);m.enter(x,1,0);')
repl('out[j]=sqrt(max(0.,out[j]));','out[j]=sqrt(max(1.e-10,out[j]));')
repl('H=13, NS=18','H=29, NS=24')
repl('score<anchor-.005','score<anchor-.002')
Path('plain.cpp').write_text(src)
