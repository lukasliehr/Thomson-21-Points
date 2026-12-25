"""Generate an untrusted optimizer on nested grids for the two 59-contact domains."""
from pathlib import Path
src=Path('coupled/build/refined.cpp').read_text()
def repl(x,y):
 global src
 assert src.count(x)==1,x
 src=src.replace(x,y)
def change(a,b,s):
 global src
 first=src.index(a)
 src=src[:first]+s+src[src.index(b,first):]
repl('H=23, NS=24, MAXG=72, MAXM=448;', 'H=25, NS=32, MAXG=193, MAXM=512;')
repl('for(int i=0;i<G;i++)edge[e][i].init(std::min(std::max(axial[i].t,lo),hi));', '''
            assert(lo>=.4399999);
            for(int i=0;i<G;i++) edge[e][i].init(lo+(hi-lo)*i/(G-1));''')
code=src[src.index('            Tpoints t={};'):src.index('            reg.push_back(t);')]
code=code.replace('Tpoints t={};','t={};').replace('continue;','return false;')
change('            int lim[3][2];','    void init(int g,int m)', '''
            int m=(G-1)/12;
            for(int i=0;i<G;i+=m)for(int j=0;j<G;j+=m)for(int k=0;k<G;k+=m){
                Tpoints t;
                if(!make(face,t,i,j,k))t.weak=-1;
                reg.push_back(t);
            }
        }
    }
    inline bool make(const Face &face,Tpoints &t,int i,int j,int k)const {
'''+code+'''
        return true;
    }
''')
repl('struct Support { const Tpoints *active[NS]; int n; };','''
struct Support {Tpoints vals[NS]; const Tpoints *active[NS]; int n=0;};
static double marg[F][3][MAXG];
static double minima[F];
''')
change('    void allocate(', '    double objective(', '''
    void allocate(int f,Support& op,const double* c,const double e[3][MAXG],bool report=false) const {
        constexpr int M=13,num=M*M*M;
        using Item=std::pair<double,int>;
        const Face &face=g.face[f];
        const auto &coarse=grid->region[f];
        assert((int)coarse.size()==num);
        double scores[num];
        double best=1.e30;
        int idx=0;
        auto mark=[&](const Tpoints &t,double v){
            for(int i=0;i<3;i++){
                double &m=marg[f][i][t.idx[i]];
                m=std::min(v,m);
            }
        };
        if(report)for(int i=0;i<3;i++)std::fill_n(marg[f][i],grid->G,1.e30);
        for(int r=0;r<num;r++){
            const Tpoints &t=coarse[r];
            double v=t.weak<0?1.e30:cost(t,c,e);
            scores[r]=v;
            if(v<best){best=v;idx=r;}
            if(report && t.weak>=0)mark(t,v);
        }
        constexpr int K0=7;
        Item choices[K0];int n=0;
        const double cut=best+.001;
        for(int r=0;r<num;r++){
            double u=scores[r];
            if(u>cut || u>1.e6)continue;
            bool ok=true;
            for(int k: {1,M,M*M}){
                if(((r/k)%M>0 && scores[r-k]<u)||((r/k)%M<M-1&&scores[r+k]<u)){ok=false;break;}
            }
            if(!ok)continue;
            int k=n;
            if(k==K0 && choices[k-1].first<u)continue;
            while(k>0 && choices[k-1].first>u){
                if(k<K0)choices[k]=choices[k-1];
                --k;
            }
            if(k<K0){choices[k]={u,r};n=std::min(K0,n+1);}
        }
        assert(n>0);
        Tpoints pts[K0*28];Item vals[K0*28];int m=0;
        for(int r=0;r<n;r++){
            Tpoints t=coarse[choices[r].second];double u=choices[r].first;
            for(int step=(grid->G-1)/24;step>=1;step/=2){
                int a=t.idx[0],b=t.idx[1],z=t.idx[2];
                for(int i=std::max(0,a-step);i<=std::min(grid->G-1,a+step);i+=step)
                for(int j=std::max(0,b-step);j<=std::min(grid->G-1,b+step);j+=step)
                for(int k=std::max(0,z-step);k<=std::min(grid->G-1,z+step);k+=step){
                    Tpoints now;
                    if(!grid->make(face,now,i,j,k))continue;
                    double v=cost(now,c,e);
                    if(report)mark(now,v);
                    if(v<u){u=v;t=now;}
                    if(step==1){vals[m]={v,m};pts[m++]=now;}
                }
            }
        }
        int keep=std::min(m,NS);assert(keep);
        std::partial_sort(vals,vals+keep,vals+m);
        op.n=keep;
        for(int i=0;i<keep;i++){op.vals[i]=pts[vals[i].second];op.active[i]=&op.vals[i];}
        if(report)minima[f]=vals[0].first;
    }
''')
change('                    double small=1e30;', '                    continue;', '''
                    allocate(j,ops[j],c,rad,true);
                    total+=minima[j];
''')
repl('grids[0].init(14,80);grids[1].init(18,96);grids[2].init(25,152);grids[3].init(36,256);grids[4].init(61,400);',
     'grids[0].init(25,104);grids[1].init(49,168);grids[2].init(49,240);grids[3].init(97,320);grids[4].init(193,512);')
repl('.00015,.000050,.000013,.0000035,.00000055','.00010,.000025,.000007,.0000018,.00000035')
repl('for(int stage=0;stage<5;stage++){', 'for(int stage=0;stage<5;stage++){')
repl('if(score<anchor-.002 && refresh>1)', 'if(score<anchor-.001 && refresh>4)')
src+="""
extern "C" void getspread(const unsigned char*raw, double *out,int stage){
  using namespace broad;Graph g(raw);auto &a=grids[stage];
  for(int e=0;e<E;e++)for(int k=0;k<a.G;k++){
   *out++=a.edge[e][k].t;
   double v=0;
   for(int f: g.edge[e].face)for(int i=0;i<3;i++)if(g.face[f].e[i]==e)
      v+=marg[f][i][k]-minima[f];
   *out++=v;
  }
}
"""
Path('crown59/build/model.cpp').write_text(src)
