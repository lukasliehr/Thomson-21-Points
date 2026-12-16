#define FILTER tri
static int tri(int aut,int proper,int flip){
    for(int i=0;i<nv;++i)if(degree[i]>8)return FALSE;
    return TRUE;
}
