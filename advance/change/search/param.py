"""Nonnegative multiplier on k - uW - vM for an excluded large-change case."""
from pathlib import Path
src=Path('model.cpp').read_text()
def repl(a,b):
    global src
    assert src.count(a)==1,a
    src=src.replace(a,b)
repl('static Grid grids[5];','static Grid grids[5];static double ub=0.,vb=0.,cap=0.;')
repl('W=f[WT]*f[WT]+f[WT+1]*f[WT+1];','W=f[WT]*f[WT]-ub*f[WT+1]*f[WT+1];')
repl('MR=2*f[WT]*f[WT]+f[WT+1]*f[WT+1]','MR=2*f[WT]*f[WT]-vb*f[WT+1]*f[WT+1]')
repl('+7*f[WT+1]*f[WT+1]','-cap*f[WT+1]*f[WT+1]')
repl('(weak+mark-7)','(cap-ub*weak-vb*mark)')
src+='\nextern "C" void setprice(int u,int v,int k){broad::ub=u;broad::vb=v;broad::cap=k;}\n'
Path('cap.cpp').write_text(src)
src=Path('verify.cpp').read_text()
repl('static I costs[F][8];','static I costs[F][8];static int ub=0,vb=0,cap=0;')
repl('10*w0+7*w1+5*w2+8*quality','10*w0-cap*w1+5*w2+8*quality')
repl('w0+w1-x[DG+ij.i]','w0-ub*w1-x[DG+ij.i]')
repl('2*w0+w1+w2+x[DG+ij.i]','2*w0-vb*w1+w2+x[DG+ij.i]')
src+='\nextern "C" void setprice(int u,int v,int k){assert(u>=0&&v>=0&&u<=2&&v<=2&&k>=1&&k<=14);broad::ub=u;broad::vb=v;broad::cap=k;}\n'
Path('bound.cpp').write_text(src)
