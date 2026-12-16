// Floating point proposals for full graph families. Use verify.cpp for acceptance.
#include "graph.hpp"
#include <numeric>
#include <random>
#include <cstring>
#include <ctime>
#include <immintrin.h>
namespace broad {
using namespace std;
using Vec = array<double,NV>;
constexpr double pi=3.141592653589793, U=167.6416224;
static double config[16]={.025,.135,.42,.08,.048,0.,.005,.00024,.000055,15,0.,0.,1.,.04,.000015,1.};
constexpr int H=9, NS=32, MAXG=23, MAXM=128;
struct Node {
    double t,f,p[K],r[2],crowd;
    void init(double s) {
        t=s;
        r[0]=sqrt(2-2*t);r[1]=sqrt(2+2*t);
        f=1/r[0];crowd=max(0.,t-.675);
        p[0]=2*t;p[1]=3*t*t-1;
        for(int k=2;k<K;k++)p[k]=((2*k+1)*t*p[k-1]-k*p[k-2])/(k+1);
    }
};
struct alignas(64) Tpoints {
    double y[18];
    int idx[3];
    int weak;
};
struct Grid {
    Node axial[MAXG], side[19][MAXM];
    alignas(64) double values[19][10][MAXM];
    int G,M;vector<Tpoints> nodes;
    void init(int g,int m) {
        assert(g<=MAXG && m<=MAXM);
        G=g;M=m;
        for(int c=0;c<19;c++) {
            int k=c%9;
            double lo=c==EDGE?.299:2*k*.299*.299/(1+(k-1)*.792)-1;
            double hi=c==EDGE?.792:c==0?.02:c==1?.398:c==2?.351:c<9?.325:.546;
            for(int i=0;i<m;i++){
            auto &z=side[c][i];
            z.init(lo+(hi-lo)*i/(m-1));values[c][0][i]=z.f;
            for(int j=0;j<K;j++)values[c][1+j][i]=-z.p[j];
            values[c][7][i]=-z.r[0];values[c][8][i]=-z.r[1];
            values[c][9][i]=(z.t>.44000000001);
        }
        }
        for(int i=0;i<g;i++){
            int sep=g/3;
            double u=(i<sep?.3007+.1392999*i/(sep-1):.44+.352*(i-sep)/(g-sep-1));
            axial[i].init(config[10]>.5?u:.299+.493*i/(g-1));
        }
        for(int i=0;i<g;i++)for(int j=0;j<g;j++)for(int k=0;k<g;k++) {
            Tpoints t={}; t.idx[0]=i;t.idx[1]=j;t.idx[2]=k;
            double a=axial[i].t,b=axial[j].t,c=axial[k].t;
            t.weak=(a<.44)+(b<.44)+(c<.44);
            if(t.weak>2)continue;
            if(t.weak){
                double h=.806*.806,w=1-h,u=a-h,v=b-h,z=c-h;
                if(w*w*w+2*u*v*z-w*(u*u+v*v+z*z)<config[11]-1e-8)continue;
            }
            for(int l=0;l<3;l++) {
                double d=1+2*a*b*c-a*a-b*b-c*c;
                t.y[15+l]=a>=.44?b+c-1-a:0.;
                t.y[12+l]=a<.44?(b+c-1-a)/sqrt(d):0.;
                t.y[4*l]=acos((a-b*c)/sqrt((1-b*b)*(1-c*c)));
                t.y[4*l+1]=(b+c)/sqrt(2+2*a);
                t.y[4*l+2]=(c-b)/sqrt(2-2*a);
                t.y[4*l+3]=sqrt(d/(1-a*a));
                double tmp=a;a=b;b=c;c=tmp;
            }
            nodes.push_back(t);
        }
    }
};
static Grid grids[5];
struct Support { const Tpoints *active[NS]; int n; };
struct Jacob {
    double p[K],r[2],crowd,weak;
    inline double eval(const Node &z) const {
        return z.f-inner_product(p,p+K,z.p,0.)-r[0]*z.r[0]-r[1]*z.r[1]+crowd*z.crowd+weak*(z.t<.44);
    }
    inline void add(const Node &z,double w) {
        for(int k=0;k<K;k++)p[k]-=w*z.p[k];
        r[0]-=w*z.r[0];r[1]-=w*z.r[1];crowd+=w*z.crowd;weak+=w*(z.t<.44);
    }
};
struct Model {
    const Graph &g;
    Grid *grid;
    bool useface=false,hinge=false,budget=false;
    double mu=.001;
    Vec scale{},best{};
    double score=-1e30;
    Support ops[F];
    int visits=0;
    Model(const Graph &a):g(a){}
    void start(Vec &x) {
        x.fill(0);scale.fill(0.);
        mt19937 gen(3);normal_distribution<double> rnd;
        double avg[]={.551,.448,.342,.227,.122,.018};
        double width[]={.041,.029,.042,.042,.026,.008};
        for(int l=0;l<K;l++)for(int k=R[l];k<R[l+1];k++)for(int i=k*N;i<(k+1)*N;i++){
            scale[i]=k==R[l]?config[0]/avg[l]:1.;
            x[i]=(k==R[l]?avg[l]:rnd(gen)*width[l]*config[12])/scale[i];
        }
    }
    void start2(Vec &x) {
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
    void enter(Vec &x,bool h,bool b) {
        useface=true;hinge=h;budget=b;
        for(int i=0;i<N;i++) {
            scale[AL+i]=config[1];x[AL+i]=config[5]*(g.deg[i]-5.4)/config[1];
            if(b)scale[WT+3]=.13;
            if(b)scale[DG+i]=config[4];
        }
        for(int i=0;i<E;i++) {
            scale[SH+i]=config[2];
            x[SH+i]=config[5]*(g.deg[g.edge[i].vertex[0]]-g.deg[g.edge[i].vertex[1]])/config[2];
        }
        for(int i=0;i<6*E;i++)scale[HG+i]=h?config[3]:0;
        for(int i=0;i<E;i++){
            if(config[13]<0){
                x[HG+6*i+2]=.013;
                x[HG+6*i+3]=.013;
            }
            scale[OR+i]=g.pair[g.edge[i].opp].nopp==1?.76:0.; x[OR+i]=.24;
            scale[DL+i]=.55; x[DL+i]=.28;
            scale[SW+i]=.067*config[15];scale[ST+i]=.45*config[15];
        }
        if(b){
            scale[WT]=.08;scale[WT+1]=.08;scale[WT+2]=.12;
            for(int i=0;i<4;i++)if(x[WT+i]==0)x[WT+i]=.12;
        }
    }
    // Nesterov smoothing of a sampled minimum. Return its value
    // and the weights for differentiation in place of the input.
    inline double smooth(double *values,int n,double smoothing,double &raw) const {
        double base=1e30;
        for(int l=0;l<n;l++)base=min(base,values[l]);
        raw+=base;
        double threshold=base+smoothing;
        for(int it=0;it<6;it++){
            double sum=0;int count=0;
            for(int j=0;j<n;j++){
                sum+=max(0.,threshold-values[j]);count+=values[j]<threshold;
            }
            if(abs(sum-smoothing)<smoothing*1.e-7)break;
            threshold+=(smoothing-sum)/max(1,count);
        }
        double val=0;
        for(int l=0;l<n;l++){
            double u=max(0.,threshold-values[l])/smoothing;
            val+=u*(values[l]+.5*smoothing*u);values[l]=u;
        }
        return val;
    }
    inline double direct(int typ,const Jacob& z,Jacob& dz,double &raw,double price,double &mark) const {
        auto &v=grid->values[typ];
        alignas(64) double scores[MAXM],active[MAXM];
        int indices[MAXM];
        auto low=_mm512_set1_pd(1e30);
        for(int j=0;j<grid->M;j+=8){
            auto a=_mm512_load_pd(v[0]+j);
            for(int k=0;k<K;k++)a=_mm512_fmadd_pd(_mm512_set1_pd(z.p[k]),_mm512_load_pd(v[k+1]+j),a);
            if(typ==1 || (typ>=11 && typ<18)){
                a=_mm512_fmadd_pd(_mm512_set1_pd(z.r[0]),_mm512_load_pd(v[7]+j),a);
                a=_mm512_fmadd_pd(_mm512_set1_pd(z.r[1]),_mm512_load_pd(v[8]+j),a);
                a=_mm512_fmadd_pd(_mm512_set1_pd(price),_mm512_load_pd(v[9]+j),a);
            }
            low=_mm512_min_pd(low,a);
            _mm512_store_pd(scores+j,a);
        }
        double base=_mm512_reduce_min_pd(low),hi=base+mu;
        __m512d stop=_mm512_set1_pd(hi);
        int n=0;
        for(int j=0;j<grid->M;j+=8){
            auto a=_mm512_load_pd(scores+j);
            int b=_mm512_cmp_pd_mask(a,stop,_CMP_LT_OQ);
            while(b){int k=j+__builtin_ctz(b);b&=b-1;active[n]=scores[k];indices[n++]=k;}
        }
        if(!n){raw+=base;return base;}
        double val;
        if(n==1){raw+=base;val=base+.5*mu;active[0]=1;}
        else val=smooth(active,n,mu,raw);
        for(int k=0;k<n;k++)if(active[k]>0){
            auto &t=grid->side[typ][indices[k]];
            dz.add(t,active[k]);
            mark+=active[k]*(t.t>.44000000001);
        }
        return val;
    }
    static inline double cost(const Tpoints &t,const double *c,const double e[3][MAXG]){
        double y=e[0][t.idx[0]]+e[1][t.idx[1]]+e[2][t.idx[2]];
        return inner_product(c,c+18,t.y,y);
    }
    void allocate(Support& op,const double* c,const double e[3][MAXG])const{
        double score[NS];
        int n=0,id=0; double high=1e30;
        for(auto &t:grid->nodes){
            double y=cost(t,c,e);if(y>=high)continue;
            if(n<NS){op.active[n]=&t;score[n++]=y;if(n<NS)continue;}
            else {op.active[id]=&t;score[id]=y;}
            high=score[id=0];
            for(int k=1;k<NS;k++)if(score[k]>high)high=score[id=k];
        }
        op.n=n;
    }
    double objective(const Vec &x,Vec &grad,bool refresh=false, bool assessment=false) {
        ++visits;
        Vec f;
        Jacob z[P]={},dz[P]={};
        for(int j=0;j<NV;j++)f[j]=x[j]*scale[j];
        grad.fill(0);
        double total=-U;
        for(int i=0;i<L;i++){total-=f[i]*f[i];grad[i]=-2*f[i];}
        for(int i=0;i<N;i++){total-=2*pi*f[AL+i];grad[AL+i]=-2*pi;}
        double raw=total;
        // budget W+2M<=10, W+M<=7, M<=5 and contact degree <=7.
        double W=0,MR=0,pr[N]={};
        if(budget){
            W=f[WT]*f[WT]+f[WT+1]*f[WT+1];
            MR=2*f[WT]*f[WT]+f[WT+1]*f[WT+1]+f[WT+2]*f[WT+2];
            total-=10*f[WT]*f[WT]+7*f[WT+1]*f[WT+1]+5*f[WT+2]*f[WT+2];
            double quality=f[WT+3]*f[WT+3],dq=-8.; total-=8*quality;
            for(int i=0;i<N;i++){
                double v=f[DG+i];
                pr[i]=v;
                // smoothed support max(4v,7v) in the degree variable
                double eps=mu*.08, h=sqrt(v*v+eps*eps);
                double w=h-quality,r=sqrt(w*w+eps*eps),a=.5*(1+w/r);
                total+=(g.deg[i]-5.5)*v-.5*(h+w+r);dq+=a;
                grad[DG+i]=g.deg[i]-5.5-(.5+a)*v/h;
            }
            grad[WT+3]=2*f[WT+3]*dq;raw=total;
        }
        for(int p=0;p<P;p++){
            auto t=g.pair[p];
            for(int l=0;l<K;l++){
                double h=0;
                for(int r=R[l];r<R[l+1];r++)h+=f[r*N+t.i]*f[r*N+t.j];
                z[p].p[l]=h;
            }
            if(budget && t.edge>=0)z[p].weak=W-pr[t.i]-pr[t.j];
        }
        double norms[E][2];Vec before=f;
        if(hinge)for(int e=0;e<E;e++)for(int b=0;b<2;b++) {
            const double *q=&f[HG+6*e+3*b];
            double v=(assessment || config[13]<0)?0.:mu*config[13];
            norms[e][b]=sqrt(v*v+inner_product(q,q+3,q,0.));
            if(config[13]<0){
                z[g.edge[e].opp].r[b]+=norms[e][b]*norms[e][b];
                for(int l=HG+6*e+3*b;l<HG+6*e+3*b+3;l++)f[l]*=norms[e][b];
            }else z[g.edge[e].opp].r[b]+=norms[e][b];
        }
        double weak=0,mark=0;
        for(int p=0;p<P;p++) {
            auto t=g.pair[p];
            if(useface && t.edge>=0)continue;
            const Node *u=grid->side[t.typ];
            double y[MAXM],price=(MR+pr[t.i]+pr[t.j]);
            if(!assessment){
                double amt=0;
                total+=direct(t.typ,z[p],dz[p],raw,price,amt);
                if(budget && t.typ>=11){mark+=amt;grad[DG+t.i]+=amt;grad[DG+t.j]+=amt;}
                continue;
            }
            for(int j=0;j<grid->M;j++)y[j]=z[p].eval(u[j])+price*(u[j].t>.44);
            if(assessment){
                total+=*min_element(y,y+grid->M);
                continue;
            }
            total+=smooth(y,grid->M,mu,raw);
            for(int j=0;j<grid->M;j++)if(y[j]>0){
                dz[p].add(u[j],y[j]);
                if(budget && u[j].t>.44){
                    mark+=y[j];grad[DG+t.i]+=y[j];grad[DG+t.j]+=y[j];
                }
            }
        }
        if(useface) {
            double he[E][MAXG];
            for(int e=0;e<E;e++)for(int j=0;j<grid->G;j++)
                he[e][j]=.5*z[g.edge[e].p].eval(grid->axial[j]);
            for(int j=0;j<F;j++){
                const auto &face=g.face[j];
                double c[18],rad[3][MAXG];
                for(int l=0;l<3;l++){
                    int e=face.e[l],s=face.sign[l];
                    const double *h=&f[HG+6*e];
                    c[15+l]=f[OR+e]*f[OR+e];
                    c[12+l]=f[DL+e]*f[DL+e];
                    c[4*l]=f[AL+face.v[l]];
                    c[4*l+1]=s*h[0]+h[3];
                    c[4*l+2]=(l==1?-1:1)*(s*h[1]+h[4]);
                    c[4*l+3]=h[2]+s*h[5];
                    for(int i=0;i<grid->G;i++)rad[l][i]=he[e][i]+s*(f[SH+e]*(grid->axial[i].t-.65)+(grid->axial[i].t<.44)*(f[SW+e]+f[ST+e]*(grid->axial[i].t-.44)));
                }
                if(assessment){
                    double small=1e30;
                    for(auto &a:grid->nodes)small=min(small,cost(a,c,rad));
                    total+=small;
                    continue;
                }
                auto &op=ops[j];if(refresh)allocate(op,c,rad);
                double y[NS];
                for(int l=0;l<op.n;l++)y[l]=cost(*op.active[l],c,rad);
                total+=smooth(y,op.n,mu,raw);
                for(int p=0;p<op.n;p++)if(y[p]>0){
                    double w=y[p];
                    auto &pt=*op.active[p];
                    for(int l=0;l<3;l++){
                        int e=face.e[l],s=face.sign[l];
                        auto &a=grid->axial[pt.idx[l]];
                        dz[g.edge[e].p].add(a,.5*w);
                        grad[AL+face.v[l]]+=w*pt.y[4*l];
                        grad[OR+e]+=w*pt.y[15+l]*2*f[OR+e];
                        grad[DL+e]+=w*pt.y[12+l]*2*f[DL+e];
                        grad[SH+e]+=w*s*(a.t-.65);
                        if(a.t<.44) {grad[SW+e]+=w*s;grad[ST+e]+=w*s*(a.t-.44);}
                        double *d=&grad[HG+6*e];
                        double u=w*pt.y[4*l+1],v=w*pt.y[4*l+2]*(l==1?-1:1),r=w*pt.y[4*l+3];
                        d[0]+=s*u;d[1]+=s*v;d[2]+=r;d[3]+=u;d[4]+=v;d[5]+=s*r;
                    }
                }
            }
        }
        if(assessment)return total;
        if(hinge)for(int e=0;e<E;e++)for(int b=0;b<2;b++){
            if(config[13]<0){
                int j=HG+6*e+3*b;
                double a=2*dz[g.edge[e].opp].r[b]+inner_product(&grad[j], &grad[j]+3,&before[j],0.)/max(1e-19,norms[e][b]);
                for(int l=j;l<j+3;l++)grad[l]=a*before[l]+grad[l]*norms[e][b];
                continue;
            }
            double a=dz[g.edge[e].opp].r[b]/max(1e-15,norms[e][b]);
            for(int l=HG+6*e+3*b;l<HG+6*e+3*b+3;l++)grad[l]+=a*f[l];
        }
        for(int p=0;p<P;p++){
            auto a=g.pair[p];
            for(int l=0;l<K;l++){
                double v=dz[p].p[l];
                for(int t=R[l];t<R[l+1];t++){
                    grad[t*N+a.i]+=v*f[t*N+a.j];
                    grad[t*N+a.j]+=v*f[t*N+a.i];
                }
            }
            if(budget && a.edge>=0){
                weak+=dz[p].weak;
                grad[DG+a.i]-=dz[p].weak;grad[DG+a.j]-=dz[p].weak;
            }
        }
        if(budget) {
            grad[WT]=2*f[WT]*(weak+2*mark-10);
            grad[WT+1]=2*f[WT+1]*(weak+mark-7);
            grad[WT+2]=2*f[WT+2]*(mark-5);
        }
        for(int i=0;i<NV;i++)grad[i]*=-scale[i];
        if(raw>score) {score=raw;best=x;}
        return -total;
    }
    double dot(const Vec &a,const Vec &b)const{return inner_product(a.begin(),a.end(),b.begin(),0.);}
    void solve(Vec &x,int maxit,int period,double threshold) {
        struct Step {Vec s,y;double rho,a;};
        Step hist[H];
        double rate=config[6];
        Vec d,z,y,h;
        score=-1e30;
        double curr=objective(x,d,true);
        double anchor=score; Vec save=x;
        int begin=0,end=0,last=0,refresh=3;
        for(int it=0;it<maxit;it++){
            if(!useface && score>threshold)break;
            if(useface && it && it-last>=refresh){
                score=-1e30;
                curr=objective(x,d,true);
                last=it; if(score>anchor){save=x;anchor=score;if(refresh<period)refresh++;}
                if(score<anchor-.15 && refresh>1){ refresh=std::max(1,refresh/2);
                    x=save; curr=objective(x,d,true);
                    begin=end=0;rate=config[6]*.3;
                }
                score=-1e30;
            }
            z=d;
            for(int t=end;t>begin;--t){
                auto &p=hist[(t-1)%H];
                p.a=dot(p.s,z)*p.rho;
                for(int j=0;j<NV;j++)z[j]-=p.a*p.y[j];
            }
            for(auto &a:z)a*=rate;
            for(int t=begin;t<end;t++){
                auto &p=hist[t%H];double a=p.a-dot(p.y,z)*p.rho;
                for(int j=0;j<NV;j++)z[j]+=p.s[j]*a;
            }
            double slope=dot(z,d),step=1,newv;
            for(int k=0;k<13;k++){
                for(int j=0;j<NV;j++)y[j]=x[j]-step*z[j];
                newv=objective(y,h);
                if(newv<=curr-.0001*step*slope)break;
                step*=max(.05,.5*step*slope/(newv-curr+step*slope));
            }
            auto &p=hist[end%H];if(end-begin>=H)begin++;
            for(int j=0;j<NV;j++){p.s[j]=y[j]-x[j];p.y[j]=h[j]-d[j];}
            double sy=dot(p.s,p.y);
            if(sy>1e-16){p.rho=1/sy;end++;rate=sy/dot(p.y,p.y);}
            x=y;d=h;curr=newv;
        }
        if(!useface)x=best;
        else {
            if(objective(x,h,false,true)<anchor)x=save;
        }
    }
};
}
extern "C" void config_fast(const double *p){for(int i=0;i<16;i++)broad::config[i]=p[i];}
extern "C" void init_fast(){using namespace broad;grids[0].init(7,32);grids[1].init(8,32);grids[2].init(9,32);grids[3].init(12,48);grids[4].init(16,80);}
extern "C" void propose(const unsigned char *raw,int *schedule,double *out,double *report) {
    using namespace broad;
    Graph G(raw); Model m(G);Vec x,y;
    m.start(x);
    for(int stage=0;stage<5;stage++){
        m.grid=&grids[stage];
        m.mu=std::array<double,5>{.0012,.00025,.00036,.00008,.00002}[stage];
        if(stage==2){m.enter(x,schedule[5],schedule[6]);if(schedule[5]==2)m.start2(x);}
        if(schedule[stage]>0)m.solve(x,schedule[stage],int(config[9]),.02);
        report[stage]=m.objective(x,y,false,true);
        for(int j=0;j<NV;j++)out[stage*NV+j]=x[j]*m.scale[j];
    }
    report[5]=m.visits;
}
extern "C" int suggest(const unsigned char *raw,int *schedule,double *out) {
    using namespace broad;
    Graph G(raw); Model m(G);Vec x;
    m.start(x);
    for(int stage=0;stage<5;stage++){
        m.grid=&grids[stage];
        m.mu=std::array<double,5>{.0012,.00030,config[7],config[8],config[14]}[stage];
        if(stage==2){m.enter(x,schedule[5],schedule[6]);if(schedule[5]==2)m.start2(x);}
        if(schedule[stage]>0)m.solve(x,schedule[stage],int(config[9]),.02);
    }
    for(int j=0;j<NV;j++)out[j]=x[j]*m.scale[j];
    if(config[13]<0)for(int j=HG;j<DG;j+=3){
        double q=sqrt(inner_product(out+j,out+j+3,out+j,0.));
        for(int i=j;i<j+3;i++)out[i]*=q;
    }
    return m.visits;
}
