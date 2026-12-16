"""Generate intermediate fit with a fast angular lower bound."""
from pathlib import Path
src=Path('../tail')
t=(src/'verify.cpp').read_text()
t=t.replace('        total+=face_min','        c[12]+=3*std::max(0,std::min({c[0],c[4],c[8]}));\n        total+=face_min')
Path('verify.cpp').write_text(t)
s=(src/'optimize.cpp').read_text()
# Omit the overly fine grids in these short fits.
s=s.replace('init(22,120)','init(16,80)')
s=s.replace('init(12,48)','init(12,48)')
s=s.replace('static Grid grids[5];','static Grid grids[5];')
s=s.replace('    void enter(Vec &x,bool h,bool b) {','''    void start2(Vec &x) {
        double coeff[]={.28514982,.16983034,.08734030,.03704730,.01185818,.00224662};
        for(int l=0;l<K;l++)for(int k=R[l];k<R[l+1];k++)for(int i=k*N;i<(k+1)*N;i++) {
            if(k==R[l])x[i]=sqrt(coeff[l])/scale[i];
            else x[i]*=config[0]*2.;
        }
        double ang[]={.43220192,.43983993,.45513773,.46892622,.48247722};
        for(int i=0;i<N;i++)x[AL+i]=ang[g.deg[i]-4]/scale[AL+i];
        for(int e=0;e<E;e++){
            x[DL+e]=sqrt(.04215966)/scale[DL+e];
            x[OR+e]=.01;
            x[SH+e]=config[5]*(g.deg[g.edge[e].vertex[0]]-g.deg[g.edge[e].vertex[1]])/scale[SH+e];
        }
    }
    void enter(Vec &x,bool h,bool b) {''')
s=s.replace('if(stage==2)m.enter(x,schedule[5],schedule[6]);','if(stage==2){m.enter(x,schedule[5],schedule[6]);if(schedule[5]==2)m.start2(x);}')
Path('optimize.cpp').write_text(s)
