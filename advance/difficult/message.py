from pathlib import Path
src=Path('verify.cpp').read_text()
s=src.replace('static I costs[F][8];','''
static I costs[F][8];
constexpr int G=96;
static I msg[E][G];
static const Graph *graph;
static int fixed[E];
struct Entry {int64_t c; int a,b,d;};
static std::vector<Entry> list[F];
static bool collect;
static void capture(int f,I c,int q){
    const auto &face=graph->face[f];int idx[3]={q/G/G,q/G%G,q%G};
    for(int r=0;r<3;r++)if(fixed[face.e[r]] && fixed[face.e[r]]!=1+tb.rad[18][idx[r]].tag)return;
    list[f].push_back({c,idx[0],idx[1],idx[2]});
}
''')
s=s.replace('return *std::min_element(price,price+8);','''if(collect){
    int f=nf-1;list[f].clear();I low=INT64_MAX;
    for(int z=0;z<7;z++){
        bool permit=true;
        for(int r=0;r<3;r++){int e=graph->face[f].e[r]; if(fixed[e] && fixed[e]!=1+(z>>r&1))permit=false;}
        if(permit)low=std::min(low,price[z]);
    }
    assert(low<INT64_MAX);I hi=low+Unit/25;
    for(int q=0;q<n*n*n;q++)if(allowed[q]==1 && values[q]<hi)capture(f,values[q]-low,q);
    for(auto k:crosses) {
        I a=values[k.i],b=values[k.j];
        if(a==INT64_MAX || b==INT64_MAX)continue;
        I m=a+((b-a)>>16)*k.t;
        if(m<hi)capture(f,m-low,k.t<32768?k.i:k.j);
    }
    }
    return *std::min_element(price,price+8);''')
s=s.replace('h[a][i]=edgeval[e][i]+v*t.shift','h[a][i]=edgeval[e][i]+s*msg[e][i]+v*t.shift')
s=s.replace('broad::Graph g(key);return', 'broad::Graph g(key); broad::graph=&g;return')
s+='''
extern "C" int discovery(const unsigned char *key,const int32_t *x,int *fx,int iter,int32_t *shifts,int iterscale) {
    using namespace broad;
    Graph g(key);graph=&g; nf=0; collect=true;
    std::memset(msg,0,sizeof msg);
    std::memcpy(fixed,fx,sizeof fixed);
    score(g,x);collect=false;
    I mu[F][3][G],mm[E][G];
    constexpr I Huge=1LL<<60;
    auto recalc=[&](int j) {
        auto &f=g.face[j];
        I h[3][G];
        for(int a=0;a<3;a++)for(int i=0;i<G;i++){mu[j][a][i]=Huge;h[a][i]=f.sign[a]*msg[f.e[a]][i];}
        for(auto p:list[j]){
            I cost=p.c+h[0][p.a]+h[1][p.b]+h[2][p.d];
            mu[j][0][p.a]=std::min(mu[j][0][p.a],cost);
            mu[j][1][p.b]=std::min(mu[j][1][p.b],cost);
            mu[j][2][p.d]=std::min(mu[j][2][p.d],cost);
        }
    };
    int total=0;for(auto &u:list)total+=u.size();
    I cap=Unit/150;
    for(int pass=0;pass<iter;pass++) {
        for(int j=0;j<F;j++)recalc(j);
        for(int e=0;e<E;e++){
            int u=g.edge[e].face[0],v=g.edge[e].face[1],a=0,b=0;
            while(g.face[u].e[a]!=e)a++;while(g.face[v].e[b]!=e)b++;
            I *x=mu[u][a],*y=mu[v][b];
            auto l=*std::min_element(x,x+G),r=*std::min_element(y,y+G);
            for(int i=0;i<G;i++){
                I dx=std::min(cap*2,x[i]-l),dy=std::min(cap*2,y[i]-r);
                mm[e][i]=std::clamp(msg[e][i]+(dy-dx)/iterscale,-cap,cap);
            }
        }
        std::memcpy(msg,mm,sizeof msg);
    }
    for(int e=0;e<E;e++)for(int i=0;i<G;i++){
        shifts[e*G+i]=int32_t(msg[e][i]>>24);
        msg[e][i]=I(shifts[e*G+i])<<24;
    }
    return total;
}
extern "C" void reset(){std::memset(broad::msg,0,sizeof broad::msg);}
'''
Path('message.cpp').write_text(s)
