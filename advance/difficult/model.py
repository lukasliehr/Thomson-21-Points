from pathlib import Path
src=Path(__file__).resolve().parents[2]/'push/tail'
s=(src/'graph.hpp').read_text().replace('NV=OR+E','Q2=OR+E,Q3=Q2+E,LT=Q3+E,NV=LT+E')
Path('graph.hpp').write_text(s)
s=(src/'optimize.cpp').read_text()
s=s[:s.index('extern "C" void init_fast()')]
s=s.replace('static Grid grids[5];','static Grid grids[5];static int status[E];')
s=s.replace('constexpr int H=9, NS=32, MAXG=23, MAXM=128;', 'constexpr int H=18, NS=20, MAXG=48, MAXM=384;')
s=s.replace('double values[19][10][MAXM];','double values[19][11][MAXM];')
s=s.replace('z.init(lo+(hi-lo)*i/(m-1));','''int t=m*3/4;z.init(hi>.44 && c!=18 ? (i<t?lo+(.44-lo)*i/(t-1):.440000001+(hi-.440000001)*(i-t)/(m-1-t)):lo+(hi-lo)*i/(m-1));''')
s=s.replace('values[c][9][i]=(z.t>.44000000001);','values[c][9][i]=(z.t>.44000000001);values[c][10][i]=std::max(0.,z.t-.44);')
s=s.replace('t-.675','t-.44').replace('a=_mm512_fmadd_pd(_mm512_set1_pd(price)','a=_mm512_fmadd_pd(_mm512_set1_pd(z.crowd),_mm512_load_pd(v[10]+j),a);\n                a=_mm512_fmadd_pd(_mm512_set1_pd(price)')
s=s.replace('scale[OR+i]=','scale[Q2+i]=config[2]*4;scale[Q3+i]=config[2]*15;scale[LT+i]=g.pair[g.edge[i].opp].nopp==1?1.1:0.;scale[OR+i]=')
s=s.replace('double weak=0,mark=0;', '''for(int e=0;e<E;e++){double a=f[LT+e]*f[LT+e];z[g.edge[e].p].crowd-=a;z[g.edge[e].opp].crowd+=a;}
        double weak=0,mark=0;''')
s=s.replace('he[e][j]=.5*z[g.edge[e].p].eval(grid->axial[j]);','he[e][j]=.5*z[g.edge[e].p].eval(grid->axial[j])+((status[e] && (grid->axial[j].t<.44)!=(status[e]==2))?4:0);')
s=s.replace('f[SH+e]*(grid->axial[i].t-.65)','(f[SH+e]+(grid->axial[i].t-.65)*(f[Q2+e]+(grid->axial[i].t-.65)*f[Q3+e]))*(grid->axial[i].t-.65)')
s=s.replace('grad[SH+e]+=w*s*(a.t-.65);','''grad[SH+e]+=w*s*(a.t-.65);
                        grad[Q2+e]+=w*s*(a.t-.65)*(a.t-.65);
                        grad[Q3+e]+=w*s*(a.t-.65)*(a.t-.65)*(a.t-.65);''')
s=s.replace('if(assessment)return total;', 'if(assessment)return total;for(int e=0;e<E;e++)grad[LT+e]=2*f[LT+e]*(dz[g.edge[e].opp].crowd-dz[g.edge[e].p].crowd);')
s=s.replace('last=0,refresh=3;', 'last=0,refresh=period;')
s=s.replace('score<anchor-.15', 'score<anchor-.015')
s+='''
extern "C" void init_warm(){using namespace broad;grids[0].init(15,96);grids[1].init(22,144);grids[2].init(29,208);grids[3].init(36,256);grids[4].init(44,352);}
extern "C" int warm(const unsigned char *raw,int *schedule,double *out,int *fixed, double *report) {
    using namespace broad;
    std::memcpy(status,fixed,sizeof status);
    Graph G(raw); Model m(G);Vec x,y;
    m.start(x);m.enter(x,1,1);
    for(int j=HG;j<DG;j+=3){
        double q=sqrt(sqrt(inner_product(out+j,out+j+3,out+j,0.)));
        for(int i=j;i<j+3;i++)out[i]=q>1e-10?out[i]/q:.002;
    }
    for(int j=0;j<NV;j++) if(m.scale[j]){
        if((j>=WT && j<WT+4) || (j>=DL && j<Q2) || j>=LT)
            out[j]=sqrt(max(1.e-6,out[j]));
        x[j]=out[j]/m.scale[j];
    }
    m.grid=&grids[4];report[0]=m.objective(x,y,false,true);
    for(int stage=0;stage<5;stage++){
        m.grid=&grids[stage];
        m.mu=std::array<double,5>{.00031,.00008,.000021,.000006,.000002}[stage];
        if(schedule[stage]>0)m.solve(x,schedule[stage],int(config[9]),.02);
        report[stage+1]=m.objective(x,y,false,true);
    }
    for(int j=0;j<NV;j++){
        out[j]=x[j]*m.scale[j];
        if((j>=WT && j<WT+4) || (j>=DL && j<Q2) || j>=LT)
            out[j]*=out[j];
    }
    for(int j=HG;j<DG;j+=3){
        double q=sqrt(inner_product(out+j,out+j+3,out+j,0.));
        for(int i=j;i<j+3;i++)out[i]*=q;
    }
    out[WT+4]=1;
    return m.visits;
}
'''
Path('model.cpp').write_text(s)
