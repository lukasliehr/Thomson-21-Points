// Floating point proposals for full graph families. Use verify.cpp for acceptance.
#include "graph.hpp"
#include <numeric>
#include <random>
#include <cstring>
#include <ctime>
namespace broad {
using namespace std;
using Vec = array<double,NV>;
constexpr double pi=3.141592653589793, U=167.6416224;
constexpr int H=29, NS=15, MAXG=60, MAXM=600;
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
    double y[12];
    int idx[3];
    int weak;
};
struct Grid {
    Node axial[MAXG], side[19][MAXM];
    int G,M;vector<Tpoints> nodes;
    void init(int g,int m) {
        assert(g<=MAXG && m<=MAXM);
        G=g;M=m;
        for(int c=0;c<19;c++) {
            int k=c%9;
            double lo=c==EDGE?.44:2*k*.44*.44/(1+(k-1)*.792)-1;
            double hi=c==EDGE?.792:c==0?.02:c%9==1?.39:.44;
            for(int i=0;i<m;i++)side[c][i].init(lo+(hi-lo)*i/(m-1));
        }
        for(int i=0;i<g;i++)axial[i].init(.44+.352*i/(g-1));
        for(int i=0;i<g;i++)for(int j=0;j<g;j++)for(int k=0;k<g;k++) {
            Tpoints t={}; t.idx[0]=i;t.idx[1]=j;t.idx[2]=k;
            double a=axial[i].t,b=axial[j].t,c=axial[k].t;
            t.weak=(a<.44)+(b<.44)+(c<.44);
            if(t.weak>2)continue;
            if(t.weak){
                double h=.806*.806,w=1-h,u=a-h,v=b-h,z=c-h;
                if(w*w*w+2*u*v*z-w*(u*u+v*v+z*z)<-1e-8)continue;
            }
            for(int l=0;l<3;l++) {
                double d=1+2*a*b*c-a*a-b*b-c*c;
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
static Grid grids[6];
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
    const double *boxes=nullptr;double spread[P]={},mean[P]={};
    Vec scale{},best{};
    double score=-1e30;
    Support ops[F];
    int visits=0;
    Model(const Graph &a):g(a){}
    void start(Vec &x) {
        x.fill(0);scale.fill(0.);
        mt19937 gen(3);normal_distribution<double> rnd;
        double avg[]={.55,.44,.329,.207,.098,.049,.04,.04,.04,.04};
        double width[]={.062,.035,.038,.025,.009,.006,.003,.003,.001,.001};
        for(int l=0;l<K;l++)for(int k=R[l];k<R[l+1];k++)for(int i=k*N;i<(k+1)*N;i++){
            scale[i]=k==R[l]?.025/avg[l]:1.;
            x[i]=(k==R[l]?avg[l]:rnd(gen)*width[l])/scale[i];
        }
    }
    void enter(Vec &x,bool h,bool b) {
        useface=true;hinge=h;budget=false;
        for(int i=0;i<N;i++) {
            scale[AL+i]=.135;
            
        }
        for(int i=0;i<E;i++)scale[SH+i]=.42;
        for(int i=0;i<6*E;i++)scale[HG+i]=h?.85:0;
        for(int i=0;i<2*E;i++)scale[DG+i]=b?(i<E?1.5:5.):0;
        if(false){
            scale[WT]=.08;scale[WT+1]=.08;scale[WT+2]=.12;
            for(int i=0;i<3;i++)if(x[WT+i]==0)x[WT+i]=.12;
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
    static inline double cost(const Tpoints &t,const double *c,const double e[3][MAXG]){
        double y=e[0][t.idx[0]]+e[1][t.idx[1]]+e[2][t.idx[2]];
        return inner_product(c,c+12,t.y,y);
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
            for(int i=0;i<N;i++){
                double v=f[DG+i];
                pr[i]=v;
                // smoothed support max(4v,7v) in the degree variable
                double eps=mu*.08, h=sqrt(v*v+eps*eps);
                total+=(g.deg[i]-5.5)*v-1.5*h;
                grad[DG+i]=g.deg[i]-5.5-1.5*v/h;
            }
            raw=total;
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
            double v=0;
            norms[e][b]=sqrt(v*v+inner_product(q,q+3,q,0.));
            z[g.edge[e].opp].r[b]+=norms[e][b]*norms[e][b];
            for(int j=HG+6*e+3*b;j<HG+6*e+3*b+3;j++)f[j]*=norms[e][b];
        }
        double weak=0,mark=0;
        for(int p=0;p<P;p++) {
            auto t=g.pair[p];
            if(useface && t.edge>=0)continue;
            const Node *u=grid->side[t.typ];
            int low=int(round(boxes[2*p]*(grid->M-1)));
            int high=int(round(boxes[2*p+1]*(grid->M-1)));
            double y[MAXM],price=(MR+pr[t.i]+pr[t.j]);
            for(int j=low;j<=high;j++)y[j]=z[p].eval(u[j])+price*(u[j].t>.44);
            if(assessment){
                double best=*min_element(y+low,y+high+1);
                total+=best;
                double wt=0,avg=0,sq=0;
                for(int j=low;j<=high;j++){
                    double cost=exp((best-y[j])/.00009);
                    double s=double(j)/(grid->M-1);
                    wt+=cost;avg+=s*cost;sq+=s*s*cost;
                }
                avg/=wt;spread[p]=sq/wt-avg*avg;mean[p]=avg;
                continue;
            }
            total+=smooth(y+low,high+1-low,mu,raw);
            for(int j=low;j<=high;j++)if(y[j]>0){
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
                double c[12],rad[3][MAXG];
                for(int l=0;l<3;l++){
                    int e=face.e[l],s=face.sign[l];
                    const double *h=&f[HG+6*e];
                    c[4*l]=f[AL+face.v[l]];
                    c[4*l+1]=s*h[0]+h[3];
                    c[4*l+2]=(l==1?-1:1)*(s*h[1]+h[4]);
                    c[4*l+3]=h[2]+s*h[5];
                    for(int i=0;i<grid->G;i++)rad[l][i]=he[e][i]+s*(grid->axial[i].t-.65)*(f[SH+e]+(grid->axial[i].t-.65)*(f[DG+e]+(grid->axial[i].t-.65)*f[DG+E+e]));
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
                        grad[SH+e]+=w*s*(a.t-.65);
                        grad[DG+e]+=w*s*(a.t-.65)*(a.t-.65);
                        grad[DG+E+e]+=w*s*(a.t-.65)*(a.t-.65)*(a.t-.65);
                        double *d=&grad[HG+6*e];
                        double u=w*pt.y[4*l+1],v=w*pt.y[4*l+2]*(l==1?-1:1),r=w*pt.y[4*l+3];
                        d[0]+=s*u;d[1]+=s*v;d[2]+=r;d[3]+=u;d[4]+=v;d[5]+=s*r;
                    }
                }
            }
        }
        if(assessment)return total;
        if(hinge)for(int e=0;e<E;e++)for(int b=0;b<2;b++){
            int j=HG+6*e+3*b;
            double a=2*dz[g.edge[e].opp].r[b]+inner_product(&grad[j], &grad[j]+3,&before[j],0.)/max(1e-19,norms[e][b]);
            for(int l=j;l<j+3;l++)grad[l]=a*before[l]+grad[l]*norms[e][b];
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
        double rate=.005;
        Vec d,z,y,h;
        score=-1e30;
        double curr=objective(x,d,true);
        int begin=0,end=0;
        for(int it=0;it<maxit;it++){
            if(!useface && score>threshold)break;
            if(useface && it && it%period==0){
                curr=objective(x,d,true);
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
        x=best;
    }
};
}
extern "C" void start(){
 using namespace broad;
 grids[0].init(11,59); grids[1].init(15,77); grids[2].init(19,123); grids[3].init(25,160);
 grids[4].init(33,255);grids[5].init(49,520);
}
extern "C" int run(const unsigned char *raw,int *schedule,double *bounds,double *out,double *report,double *pivot) {
    using namespace broad;
    Graph G(raw); Model m(G);Vec x,y;
    m.start(x);m.enter(x,1,schedule[5]);
    for(int j=0;j<NV;j++) if(m.scale[j]) x[j]=out[j]/m.scale[j];
    for(int i=HG;i<DG;i+=3) {
        double g=pow(inner_product(out+i,out+i+3,out+i,0.),.25);
        if(g>0)for(int j=0;j<3;j++)x[i+j]/=g;
        else x[i]=.001;
    }
    m.boxes=bounds;
    for(int stage=0;stage<6;stage++){
        m.grid=&grids[stage];
        m.mu=std::array<double,6>{.0007,.00022,.000048,.000010,.000002,0}[stage];
        if(stage<5 && schedule[stage]>0)m.solve(x,schedule[stage],stage<2?15:35,.02);
        report[stage]=m.objective(x,y,false,true);
        for(int j=0;j<NV;j++)out[j]=x[j]*m.scale[j];
        for(int i=HG;i<DG;i+=3){
            double g=sqrt(inner_product(out+i,out+i+3,out+i,0.));
            for(int j=0;j<3;j++)out[i+j]*=g;
        }
    }
    for(int p=0;p<P;p++){
        pivot[2*p]=m.spread[p];pivot[2*p+1]=m.mean[p];
    }
    return NV;
}
