#include <cmath>
#include <algorithm>
#include <array>
using std::array;
using V=array<double,3>;
static double dot(const V &x,const V &y){return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];}
static V operator+(const V&x,const V&y){return {x[0]+y[0],x[1]+y[1],x[2]+y[2]};}
static V operator-(const V&x,const V&y){return {x[0]-y[0],x[1]-y[1],x[2]-y[2]};}
static V operator*(double a,const V&x){return {a*x[0],a*x[1],a*x[2]};}
struct Matrix {
    V a[3]={{1,0,0},{0,1,0},{0,0,1}};
    V operator*(const V& x)const{return {dot(a[0],x),dot(a[1],x),dot(a[2],x)};}
    void update(double f, const V&x, const V&y){for(int i=0;i<3;i++)a[i]=a[i]+(f*x[i])*y;}
};
static double inner(const double *x,const double *y,int n){double r=0;for(int i=0;i<n;++i)r+=x[i]*y[i];return r;}
static void cheb(double a,double scale,int n,double *x,double *y){
    x[0]=1;y[0]=0;x[1]=a;y[1]=scale;
    for(int k=2;k<n;k++){x[k]=2*a*x[k-1]-x[k-2];y[k]=2*scale*x[k-1]+2*a*y[k-1]-y[k-2];}
}
struct Eval {
    int N,K,H,P,L,mode,aux;
    double lo,top,theta;
    const double *x;
    double eval(const V &a,const V &I,V& grad)const{
        constexpr int M=64;
        double B[3][M],D[3][M],BB[3][M];
        double w[3],W[3],f[3],F[3],T[3],Td[3];
        double q[3],qm[3],p[3],pm[3];
        V dq[3],dqm[3];
        V g={0.,0.,0.};
        double h=1./(N-2.),r=6.*h/((N-1.)*N),v=-x[0];
        for(int i=0;i<3;i++){
            w[i]=cos(a[i]); W[i]=1-w[i]*w[i]; f[i]=1/sqrt(2-2*w[i]);F[i]=f[i]*f[i]*f[i];
            v+=f[i]*h;g[i]+=F[i]*h;
            cheb((2*w[i]-lo-top)/(top-lo),2/(top-lo),std::max(K+1,H),B[i],D[i]);
            T[i]=inner(B[i],x+1,H);
            Td[i]=inner(D[i],x+1,H);
            q[i]=p[i]=1; qm[i]=pm[i]=0; dq[i]=dqm[i]={0.,0.,0.};
        }
        for(int i=0;i<3;i++){
            int j=(i+1)%3,l=(i+2)%3;
            double m=w[l]-w[i]*w[j], d=F[i]*T[j]+F[j]*T[i];
            v-=m*d+2*h*W[i]*F[i]*T[i];
            g[i]+=w[j]*d-m*(3*f[i]*f[i]*F[i]*T[j]+F[j]*Td[i]);
            g[j]+=w[i]*d-m*(3*f[j]*f[j]*F[j]*T[i]+F[i]*Td[j]);
            g[l]-=d;
            g[i]-=2*h*F[i]*((3*f[i]*f[i]*W[i]-2*w[i])*T[i]+W[i]*Td[i]);
        }
        const double *mat=x+H+1;
        for(int k=0;k<=K;k++){
            int n=K-k+1,e=mode&&k<7,sz=n+e;
            double store[3],storeD[3];
            for(int i=0;i<3;i++){
                if(e){store[i]=B[i][n];storeD[i]=D[i][n];B[i][n]=I[i];D[i][n]=0;}
                for(int l=0;l<sz;l++)BB[i][l]=inner(mat+l*sz,B[i],sz);
            }
            for(int i=0;i<3;i++){
                int j=(i+1)%3,l=(i+2)%3;
                double b=inner(BB[i],B[j],sz),c=inner(BB[i],B[i],sz);
                v-=2*(q[i]*b+h*p[i]*c);
                g=g-2*b*dq[i];
                g[i]-=2*q[i]*inner(BB[j],D[i],sz)+4*h*(p[i]*inner(BB[i],D[i],sz)-k*w[i]*pm[i]*c);
                g[j]-=2*q[i]*inner(BB[i],D[j],sz);
                double A=w[l]-w[i]*w[j],C=W[i]*W[j],s=k?2:1;
                double nq=s*A*q[i]-C*qm[i];
                V ndq=s*A*dq[i]-C*dqm[i];
                ndq[i]+=-s*w[j]*q[i]+2*w[i]*W[j]*qm[i];
                ndq[j]+=-s*w[i]*q[i]+2*w[j]*W[i]*qm[i];
                ndq[l]+=s*q[i];
                qm[i]=q[i];q[i]=nq;dqm[i]=dq[i];dq[i]=ndq;
                pm[i]=p[i];p[i]*=W[i];
            }
            if(e)for(int i=0;i<3;i++){B[i][n]=store[i];D[i][n]=storeD[i];}
            mat+=sz*sz;
        }
        for(int zz=0;zz<aux;zz++){
            int typ=mat[0],par=mat[1],side=mat[2];mat+=3;
            double l0=side?theta:lo,l1=side?top:theta;
            for(int i=0;i<3;i++)if(I[i]==side){
                int j=(i+1)%3,l=(i+2)%3;
                double b[M],d[M],mb[M];
                cheb((2*w[i]-l0-l1)/(l1-l0),2/(l1-l0),L,b,d);
                for(int y=0;y<L;y++)mb[y]=inner(mat+y*L,b,L);
                double fac=std::abs(typ)==1?typ*(I[j]+I[l]+2*h*(I[i]-par)):-(I[j]*I[l]-h*par);
                v-=fac*inner(mb,b,L);g[i]-=2*fac*inner(mb,d,L);
            }
            mat+=L*L;
        }
        for(int i=0;i<3;i++){
            double z=1,t0=0,dz=0,d0=0;
            for(int k=1;k<=P;k++){
                double zn=((2*k-1)*w[i]*z-(k-1)*t0)/k;
                double dn=((2*k-1)*(z+w[i]*dz)-(k-1)*d0)/k;
                v-=mat[k-1]*(2*h*zn+N*r/3);
                g[i]-=mat[k-1]*2*h*dn;
                t0=z;z=zn;d0=dz;dz=dn;
            }
            grad[i]=-sin(a[i])*g[i];
        }
        if(mode)v+=mat[P+int(I[0]+I[1]+I[2])];
        return v;
    }
};
static V positive_direction(const Matrix&H,const V&g,const V&a,const V&lower,const V&upper){
    const V norms[10]={{1,0,0},{0,1,0},{0,0,1},{-1,0,0},{0,-1,0},{0,0,-1},{1,-1,-1},{-1,1,-1},{-1,-1,1},{1,1,1}};
    double rhs[10]={upper[0],upper[1],upper[2],-lower[0],-lower[1],-lower[2],0,0,0,2*M_PI};
    V d=-1*(H*g),hn[10]; double lam[10]={},inv[10];
    for(int i=0;i<10;i++){hn[i]=H*norms[i];inv[i]=1/dot(norms[i],hn[i]);rhs[i]-=dot(norms[i],a);}
    for(int k=0;k<32;k++){
        double err=0;
        for(int i=0;i<10;i++){
            double dx=std::max(-lam[i],(dot(norms[i],d)-rhs[i])*inv[i]);
            lam[i]+=dx;d=d-dx*hn[i];err=std::max(err,std::abs(dx));
        }
        if(err<1e-12)break;
    }
    for(int i=0;i<10;i++)if(dot(norms[i],d)>rhs[i]+1e-9)return {};
    return d;
}
extern "C" void compute(int N,int K,int H,int P,int L,int mode,int aux,double lo,double top,double theta,const double*x,int n,V* a,V* I,double*val,V*grad,int rounds){
    Eval e={N,K,H,P,L,mode,aux,lo,top,theta,x};
    for(int z=0;z<n;z++){
        V t=a[z],g,l,u;double f=e.eval(t,I[z],g);
        Matrix m;for(int i=0;i<3;i++){
            l[i]=acos(mode&&!I[z][i]?theta:top);u[i]=acos(mode&&I[z][i]?theta:lo);
            m.a[i][i]=2.;
        }
        for(int it=0;it<rounds;it++){
            V d=positive_direction(m,g,t,l,u);
            if(dot(d,g)>-1e-18){m=Matrix();d=positive_direction(m,g,t,l,u);if(dot(d,g)>-1e-19)break;}
            V g2;
            double f2=e.eval(t+d,I[z],g2);
            for(int j=0;j<20&&f2>f+1e-4*dot(g,d);j++){
                d=.5*d;f2=e.eval(t+d,I[z],g2);
            }
            if(f2>=f)break;
            V y=g2-g;double sy=dot(d,y);
            if(sy>1e-20){
                if(it==0){
                    double s=sy/dot(y,y);
                    for(int i=0;i<3;i++)m.a[i][i]=std::clamp(s,1.,1.e4);
                }
                V hy=m*y;
                m.update((sy+dot(y,hy))/(sy*sy),d,d);
                m.update(-1/sy,hy,d);m.update(-1/sy,d,hy);
            }
            t=t+d;f=f2;g=g2;
        }
        a[z]=t;grad[z]=g;val[z]=f;
    }
}
