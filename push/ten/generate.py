"""Combine order's two extra face functions with general's K=10 and cubic sharing."""
from pathlib import Path
src=Path('../general')
d=Path('../order')
for f in ['graph.hpp','verify.cpp','optimize.cpp','tables.py','boundary.py','bench.py','build.sh','fast.py','extra.py']:
    t=(src/f).read_text() if f!='extra.py' else (d/f).read_text()
    if f=='graph.hpp':
        t=t.replace('NV=Q3+E','DL=Q3+E, OR=DL+E,NV=OR+E')
        t=t[:t.index('++p.nopp;')]+'++p.nopp;'+(d/f).read_text().split('++p.nopp;')[1]
    if f=='verify.cpp':
        a=(d/f).read_text()
        t=t[:t.index('static Table tb;')]+a[a.index('static Table tb;'):a.index('    I coeff[P]')]+t[t.index('    I coeff[P]'):]
        t=t[:t.index('            c[4*a]=x[AL')]+a[a.index('            assert(extra.size()==tb.nodes.size());'):]
        t=t.replace('c[16]={}','c[22]={}')
        assert 'c[22]' in t
    if f=='optimize.cpp':
        a=(d/'repair.cpp').read_text()
        t=t[:t.index('struct alignas(64) Tpoints')]+a[a.index('struct alignas(64) Tpoints'):a.index('    alignas(64) double values')]+t[t.index('    alignas(64) double values'):]
        t=t[:t.index('        for(int i=0;i<g;i++){')]+a[a.index('        for(int i=0;i<g;i++){'):a.index('    void start(Vec')]+t[t.index('    void start(Vec'):]
        t=t.replace('c==0?.02:c==1?.40:c<9?.44:.5458','c==0?.02:c==1?.398:c==2?.351:c<9?.325:.546')
        t=t.replace('if(typ>=11 && typ<18)','if(typ==1 || (typ>=11 && typ<18))')
        t=t.replace('scale[SW+i]=',a[a.index('scale[OR+i]='):a.index('scale[SW+i]=')]+'scale[SW+i]=')
        t=t.replace('c,c+12','c,c+18').replace('c[12],rad','c[18],rad')
        t=t.replace('c[4*l]=f[AL',a[a.index('c[15+l]=f[OR'):a.index('c[4*l]=f[AL')]+'c[4*l]=f[AL')
        t=t.replace('grad[SH+e]+=w*s*',a[a.index('grad[OR+e]+=w*'):a.index('grad[SH+e]+=w*s*')]+'grad[SH+e]+=w*s*')
        t=t[:t.index('    void solve(Vec')]+a[a.index('    void solve(Vec'):a.index('extern "C" void init_fast')]+t[t.index('extern "C" void init_fast'):]
        t=t.replace('NS=16','NS=32')
    if f=='tables.py':
        t=t.replace('Q(2,100) if not c else (Q(40,100) if c==1 else CUT if c<9 else Q(5458,10000))','Q(20 if c==0 else 398 if c==1 else 351 if c==2 else 325 if c<9 else 546,1000)')
        t=t.replace('c>=11 and c<18','(c==1 or (c>=11 and c<18))')
    if f=='bench.py':
        t=t.replace('924:1619','924:1733').replace('x[:,1386:1390]**=2','x[:,1386:1390]**=2;x[:,1619:1733]**=2')
    if f=='fast.py':t=(d/f).read_text().replace('1220','1733')
    Path(f).write_text(t)
