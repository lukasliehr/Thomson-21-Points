/* Select maximum degree eight in a fixed plantri 5.8 shard. */
#define FILTER tri8
static int tri8(int aut,int proper,int flip){
    int i,k=0;
    for(i=0;i<nv;++i){
        if(degree[i]>8)return FALSE;
        if(degree[i]==8)++k;
    }
    return k>0;
}
