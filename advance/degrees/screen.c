/* A plantri 5.8 filter for the broad cover; output every unproved record. */
#define FILTER deg_test
#define SUMMARY deg_summary
#include "price.h"
#include <assert.h>
#ifdef NDEBUG
#error Assertions required
#endif
static long long deg_census[5],deg_open[5];
static int deg_test(int aut,int proper,int mirror) {
    assert(nv==21 && ne==114);
    int h=0;
    for(int i=0;i<21;i++){
        int d=degree[i];
        if(d>8)return FALSE;
        assert(d>=4);
        if(d==8)h=4;
        if(d==7 && h<3)++h;
    }
    ++deg_census[h];
    if(h<2)return FALSE; /* these two complete streams have separate proofs */
    long long b=deg_base;
    int count=0;
    for(int i=0;i<21;i++){
        int j=degree[i]-4;b+=deg_vertex[j];
        EDGE *start=firstedge[i],*e=start;
        do {
            int u=e->end,v=e->next->end;
            if(u>i && v>i){
                b+=deg_face[25*j+5*(degree[u]-4)+(degree[v]-4)];
                ++count;
            }
            e=e->next;
        } while(e!=start);
    }
    assert(count==38);
    if(b>0)return FALSE;
    ++deg_open[h];return TRUE;
}
static void deg_summary(void){
    for(int i=0;i<5;i++)fprintf(stderr,"stratum %d %lld %lld\n",i,deg_census[i],deg_open[i]);
}
