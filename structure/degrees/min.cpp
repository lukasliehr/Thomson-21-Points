#include "../threepoint/slack.cpp" // vector arithmetic and positive_direction
struct Mark {
 const double *data;
 double eval(const V &a,V& grad)const{
   int F=data[0],N=data[1];
   const double *q=data+2;
   double lo[3],hi[3],T[3][64],D[3][64],f[3],F3[3],B[3],w[3],W[3];
   V g={};
   double val=0;
   for(int i=0;i<3;i++){
     lo[i]=*q++;hi[i]=*q++;B[i]=*q++;
     w[i]=cos(a[i]); W[i]=1-w[i]*w[i]; f[i]=1/sqrt(2-2*w[i]);F3[i]=f[i]*f[i]*f[i];
     cheb((2*w[i]-lo[i]-hi[i])/(hi[i]-lo[i]),2/(hi[i]-lo[i]),N,T[i],D[i]);
     val+=inner(T[i],q,N)+B[i]*f[i];g[i]+=inner(D[i],q,N)+B[i]*F3[i];q+=N;
   }
   for(int i=0;i<3;i++)cheb((2*w[i]+1-hi[2])/(1+hi[2]),2/(1+hi[2]),N,T[i],D[i]);
   for(int k=0;k<3;k++){
     int i=*q++,j=*q++,l=3-i-j;
     int K=*q++;
     double Li=inner(T[i],q,F),Di=inner(D[i],q,F);q+=F;
     double Lj=inner(T[j],q,F),Dj=inner(D[j],q,F);q+=F;
     double A=w[l]-w[i]*w[j],C=W[i]*W[j],d=F3[i]*Lj+F3[j]*Li;
     val-=A*d+B[i]*W[i]*F3[i]*Li+B[j]*W[j]*F3[j]*Lj;
     g[i]+=w[j]*d-A*(3*f[i]*f[i]*F3[i]*Lj+F3[j]*Di);
     g[j]+=w[i]*d-A*(3*f[j]*f[j]*F3[j]*Li+F3[i]*Dj);
     g[l]-=d;
     g[i]-=B[i]*F3[i]*((3*f[i]*f[i]*W[i]-2*w[i])*Li+W[i]*Di);
     g[j]-=B[j]*F3[j]*((3*f[j]*f[j]*W[j]-2*w[j])*Lj+W[j]*Dj);
     double qq=1,qm=0,pi=1,pj=1,pim=0,pjm=0;
     V dqq={},dqm={};
     for(int m=0;m<K;m++){
       int n=K-m;
       double cu=0,du=0,dv=0,su=0,sv=0,sud=0,svd=0;
       for(int r=0;r<n;r++){
         double a1=inner(q,T[j],n),a2=inner(q,D[j],n);q+=n;
         cu+=a1*T[i][r];du+=a1*D[i][r];dv+=a2*T[i][r];
       }
       if(B[i]){for(int r=0;r<n;r++){double a1=inner(q,T[i],n);q+=n;su+=a1*T[i][r];sud+=a1*D[i][r];}}
       if(B[j]){for(int r=0;r<n;r++){double a1=inner(q,T[j],n);q+=n;sv+=a1*T[j][r];svd+=a1*D[j][r];}}
       val-=2*cu*qq+B[i]*pi*su+B[j]*pj*sv;
       g=g-2*cu*dqq;
       g[i]-=2*du*qq+2*B[i]*(sud*pi-m*w[i]*pim*su);
       g[j]-=2*dv*qq+2*B[j]*(svd*pj-m*w[j]*pjm*sv);
       double s=m?2:1,qn=s*A*qq-C*qm;
       V dqn=s*A*dqq-C*dqm;
       dqn[i]+=-s*w[j]*qq+2*w[i]*W[j]*qm;dqn[j]+=-s*w[i]*qq+2*w[j]*W[i]*qm;dqn[l]+=s*qq;
       qm=qq;qq=qn;dqm=dqq;dqq=dqn;pim=pi;pi*=W[i];pjm=pj;pj*=W[j];
     }
   }
   for(int i=0;i<3;i++)grad[i]=-sin(a[i])*g[i];
   return val;
 }
};
extern "C" void minimize_mark(const double*x,int n,V* a,double*val,int rounds){
    Mark e={x};
    for(int z=0;z<n;z++){
        V t=a[z],g,l,u;double f=e.eval(t,g);
        Matrix m;for(int i=0;i<3;i++){
            int h=2+i*(3+int(x[1]));l[i]=acos(x[h+1]);u[i]=acos(x[h]);
            m.a[i][i]=4.;
        }
        for(int it=0;it<rounds;it++){
            V d=positive_direction(m,g,t,l,u);
            if(dot(d,g)>-1e-18){m=Matrix();d=positive_direction(m,g,t,l,u);if(dot(d,g)>-1e-19)break;}
            V g2;
            double f2=e.eval(t+d,g2);
            for(int j=0;j<20&&f2>f+1e-4*dot(g,d);j++){
                d=.5*d;f2=e.eval(t+d,g2);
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
        a[z]=t;val[z]=f;
    }
}
