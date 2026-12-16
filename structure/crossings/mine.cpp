// Fast floating point evaluation of one affine triple residual. Only used for proposing cuts.
#include <algorithm>
#include <cmath>
#include <cstdint>
static inline double eval(double u,double v,double w,const double* par) {
    auto take=[&](int n){const double*p=par;par+=n;return p;};
    int N=*par++, j=*par++, K=*par++, L=*par++, st=*par++, d=*par++, maxdeg=*par++;
    double a=*par++, b=*par++, c=*par++, gam=*par++;
    const double* z=take(L),*lambda=take(2*st),*g=take(K+1),*h=take(K+1);
    double p[3]={u,v,w},B[3][26],Q[3][14],r[3],pot[3];
    for(int i=0;i<3;i++){r[i]=1-p[i]*p[i];pot[i]=1/std::sqrt(2-2*p[i]);}
    for(int i=0;i<3;i++){
        int ii=(i+1)%3,kk=(i+2)%3;bool e=i>=3-j;
        double t=p[i],f=pot[i],y=p[ii],s=p[kk],l=e?a:-1.,up=e?b:a,x=(2*t-up-l)/(up-l);
        B[i][0]=1;B[i][1]=x;
        for(int q=2;q<13;q++)B[i][q]=2*x*B[i][q-1]-B[i][q-2];
        Q[i][0]=1;Q[i][1]=s-t*y;
        for(int q=2;q<=K;q++)Q[i][q]=2*Q[i][1]*Q[i][q-1]-r[i]*r[ii]*Q[i][q-2];
        double P0=1,P1=t,F=0;
        for(int q=1;q<=L;q++){
            F+=z[q-1]*P1;
            double P2=((2*q+1)*t*P1-q*P0)/(q+1);P0=P1;P1=P2;
        }
        c+=(gam*f-2*F)/(N-2);
        double S=0;
        for(int q=0;q<st;q++)S+=lambda[st*e+q]*B[i][q];
        c+=S*((1+t)*f/(N-2)+(s-t*y)*pot[ii]*pot[ii]*pot[ii]+(y-t*s)*pot[kk]*pot[kk]*pot[kk]);
    }
    double rp[3]={1.,1.,1.};
    for(int k=0;k<=K;k++){
        int G=g[k],H=h[k],m=G+H;
        auto M=take(m*m);
        for(int i=0;i<3;i++){
            int ii=(i+1)%3;bool e=i>=3-j,e2=ii>=3-j;
            double d1=0,d2=0;
            for(int q=0;q<(e?H:G);q++){
                auto row=M+m*(q+e*G);double s1=0,s2=0;
                for(int r=0;r<(e?H:G);r++)s1+=row[r+e*G]*B[i][r];
                for(int r=0;r<(e2?H:G);r++)s2+=row[r+e2*G]*B[ii][r];
                d1+=B[i][q]*s1;d2+=B[i][q]*s2;
            }
            c-=2*(rp[i]*d1/(N-2)+Q[i][k]*d2);rp[i]*=r[i];
        }
    }
    if(d){
        for(int i=0;i<3;i++){
            int e=i>=3-j,jj=j-e;
            double wt[3]={jj+2.*(e-4)/(N-2),2.*(maxdeg-e)/(N-2)-jj,2./(N-2)-(jj==2)};
            for(int k=0;k<2+e;k++){
                const double* M=par+(2*e+k)*d*d;double s=0;
                for(int r=0;r<d;r++)for(int l=0;l<d;l++)s+=B[i][r]*B[i][l]*M[r*d+l];
                c-=wt[k]*s;
            }
        }
    }
    if(j==4){
        double t[3]={u,v,w};std::sort(t,t+3);
        auto g=[](double z){return z-.72+(z-.72)*(z-.72)/.5344;};
        c-=par[1]+par[0]*(g(t[1])+g(t[2])-.823*(t[0]-.44));
    }
    return c;
}
extern "C" void many(int n,const double* p,const double* par,double* out) {
    for(int i=0;i<n;i++)out[i]=eval(p[3*i],p[3*i+1],p[3*i+2],par);
}
extern "C" double angular(const double* x,const double* par,double* grad){
    double p[3];for(int i=0;i<3;i++)p[i]=std::cos(x[i]);
    double v=eval(p[0],p[1],p[2],par);
    constexpr double eps=0.0000005;
    for(int i=0;i<3;i++){
        double t=p[i];p[i]=t+eps;double hi=eval(p[0],p[1],p[2],par);
        p[i]=t-eps;double lo=eval(p[0],p[1],p[2],par);
        grad[i]=(hi-lo)*(-std::sin(x[i])/(2*eps))*1.e5;p[i]=t;
    }
    return v*1.e5;
}
