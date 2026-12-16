/* Plugin, plantri 5.8, -c4 with 21 vertices */
#define FILTER tri
#define SUMMARY tally
static unsigned long long table[22][22][22];
static int tri(int nbtot,int nbop,int doflip){
 int i,ex=0,n4=0,mx=0;
 for(i=0;i<nv;++i){
  if(degree[i]==4)++n4;
  if(degree[i]>6)ex+=degree[i]-6;
  if(degree[i]>mx)mx=degree[i];
 }
 if(ex>21)ex=21;
 ++table[mx][ex][n4];
 return (mx<=6);
}
static void tally(void){
 int i,j,k;
 for(i=0;i<=21;++i)for(j=0;j<=21;++j)for(k=0;k<=21;++k)
  if(table[i][j][k])fprintf(stderr,"%d %d %d %llu\n",i,j,k,table[i][j][k]);
}
