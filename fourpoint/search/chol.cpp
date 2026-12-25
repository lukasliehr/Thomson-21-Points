#include <cstdio>
#include <cmath>
#include <algorithm>
#include <omp.h>
extern "C" {
void dpotrf_(const char*,const int*,double*,const int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dgemm_(const char*,const char*,const int*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,double*,const int*);
}
using namespace std;
extern "C" int chol(int n,int width,int workers,double *X) {
    auto cell=[&](int i,int j){return X+size_t(j)*n+i;};
    const double one=1.,neg=-1.;
    int err=0;
    #pragma omp parallel num_threads(workers)
    {
        for(int k=0;k<n;k+=width){
            const int d=min(width,n-k);int last=(n-k+width-1)/width-1;
            #pragma omp single
            {int e=0;dpotrf_("U",&d,cell(k,k),&n,&e);if(e)err=k+e;}
            if(err)break;
            #pragma omp for schedule(dynamic)
            for(int j=k+width;j<n;j+=width){
               const int q=min(width,n-j);
               dtrsm_("L","U","T","N",&d,&q,&one,cell(k,k),&n,cell(k,j),&n);
            }
            #pragma omp for schedule(dynamic)
            for(int r=0;r<last*(last+1)/2;r++){
                int c=int((sqrt(8.*r+1)-1)/2);
                int i=k+width*(1+r-c*(c+1)/2),j=k+(c+1)*width;
                int a=min(width,n-i),b=min(width,n-j);
                if(i==j)dsyrk_("U","T",&a,&d,&neg,cell(k,i),&n,&one,cell(i,i),&n);
                else dgemm_("T","N",&a,&b,&d,&neg,cell(k,i),&n,cell(k,j),&n,&one,cell(i,j),&n);
            }
        }
    }
    return err;
}
