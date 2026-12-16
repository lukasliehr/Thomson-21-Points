"""Generate the family search with the additional local Delaunay test."""
from pathlib import Path
src=Path('../fast/enhanced')
for f in ['graph.hpp','optimize.cpp','bench.py','build.sh','fast.py','verify.cpp','tables.py','boundary.py']:
    t=(src/f).read_text()
    if f=='graph.hpp':
        t=t.replace('NV=ST+E','DL=ST+E, NV=DL+E')
    if f=='optimize.cpp':
        t=t.replace('double y[12];','double y[15];')
        t=t.replace('t.y[4*l]=acos','t.y[12+l]=a<.44?(b+c-1-a)/sqrt(d):0.;\n                t.y[4*l]=acos')
        t=t.replace('scale[SW+i]=','scale[DL+i]=config[11]<0?0.:.55; x[DL+i]=.28;\n            scale[SW+i]=')
        t=t.replace('config[11]-1e-8','0.-1e-8')
        t=t.replace('c,c+12','c,c+15').replace('c[12],rad','c[15],rad')
        t=t.replace('c[4*l]=f[AL','c[12+l]=f[DL+e]*f[DL+e];\n                    c[4*l]=f[AL')
        t=t.replace('grad[AL+face.v[a]]','grad[AL+face.v[a]]')
        t=t.replace('grad[SH+e]+=w*s*','grad[DL+e]+=w*pt.y[12+l]*2*f[DL+e];\n                        grad[SH+e]+=w*s*')
    if f in ['fast.py','bench.py']:
        t=t.replace('1106','1163')
        if f=='bench.py':t=t.replace('x[:,987:991]**=2','x[:,987:991]**=2; x[:,1106:1163]**=2')
    Path(f).write_text(t)
