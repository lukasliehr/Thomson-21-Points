"""Price the choice of diagonal for strong edges with one opposite hinge."""
from pathlib import Path
src=Path('../diagonal')
for to,name in [('graph.hpp','graph.hpp'),('build.sh','build.sh'),('verify.cpp','verify.cpp'),('optimize.cpp','fine.cpp'),('fast.py','fast.py'),('bench.py','bench.py'),('tables.py','tables.py'),('extra.py','extra.py')]:
    t=(src/name).read_text()
    if name=='graph.hpp':t=t.replace('NV=DL+E','OR=DL+E, NV=OR+E')
    if name=='verify.cpp':
        t=t.replace('val[3];','val[6];').replace('sizeof(Extra)==3*4','sizeof(Extra)==6*4')
        t=t.replace('h:extra)for(int a=0;a<3','h:extra)for(int a=0;a<6')
        t=t.replace('for(int r=0;r<3;r++)values[q]','for(int r=0;r<6;r++)values[q]')
        t=t.replace('c[19]={};','c[22]={};').replace('c[16+a]=x[DL+e];','''c[16+a]=x[DL+e];
            if(x[OR+e]<0 || (x[OR+e]!=0 && g.pair[g.edge[e].opp].nopp!=1))return INT64_MIN;
            c[19+a]=x[OR+e];''')
    if name=='extra.py':
        t=t.replace('n*n*n,3','n*n*n,6')
        t=t.replace("    print('PASS extra",'''    for i,x in enumerate(g):
        if v[i][2]:continue
        for j,y in enumerate(g):
            for k,z in enumerate(g):
                lo=(y+z-L-x)*P//L
                assert abs(lo)<4*P
                out[mesh[i,j,k],3]=lo
                out[mesh[k,i,j],4]=lo
                out[mesh[j,k,i],5]=lo
    print('PASS extra''')
    if name in ['fast.py','bench.py']:t=t.replace('1163','1220')
    if name=='fine.cpp':
        t=t.replace('y[15];','y[18];').replace('t.y[12+l]=','t.y[15+l]=a>=.44?b+c-1-a:0.;\n                t.y[12+l]=')
        t=t.replace('scale[DL+i]=config[11]<0?0.:.55;','scale[OR+i]=g.pair[g.edge[i].opp].nopp==1?.76:0.; x[OR+i]=.24;\n            scale[DL+i]=.55;')
        t=t.replace('c,c+15','c,c+18').replace('c[15],rad','c[18],rad')
        t=t.replace('c[12+l]=f[DL','c[15+l]=f[OR+e]*f[OR+e];\n                    c[12+l]=f[DL')
        t=t.replace('grad[DL+e]+=w*','grad[OR+e]+=w*pt.y[15+l]*2*f[OR+e];\n                        grad[DL+e]+=w*')
    Path(to).write_text(t)
