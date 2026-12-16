/* plantri 5.8, -c4 -g 21. Contact triangulations with 2 or more sevens. */
#define FILTER tri21
static int tri21(int nbtot,int nbop,int doflip){
 int i,d=0,s=0;
 for(i=0;i<nv;++i){
  if(degree[i]>7 || degree[i]<4)return FALSE;
  d+=(degree[i]==4);
  s+=(degree[i]==7);
 }
 return s>=2 && s+d<=8;
}
