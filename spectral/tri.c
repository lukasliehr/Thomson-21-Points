/* plantri 5.8 filter for degree-capped triangulation samples. */
#define FILTER tri
static int tri(int nbtot,int nbop,int doflip){
    int i,k=0;
    for(i=0;i<nv;++i) {
       if (degree[i]>7) return FALSE;
       k+=degree[i]==7;
    }
    return k<=1;
}
