// At each face keep candidates within 6 * cap of its eventual minimum.
// No admissible change of prices can make a discarded candidate necessary.
// For a clipped edge the two nonnegative weights interpolate one interval.
constexpr int G=FACE_GRID;
static_assert(G==96 || G==156);
constexpr int W=G/3, weak_steps=W-1, strong_steps=G-W-1;
struct Node {
    I value;
    int a,b,w;
    Node(I y,int q,int p,int t):value(y),a(q),b(p),w(t){}
};
static std::vector<Node> active[F];
static I cap;
static void capture(int j,I x,int a,int b=-1,int w=0) {
    active[j].emplace_back(x,a,b,w);
}
static I balance(const Graph& g,int rounds) {
    I delta[E][G]={};
    I gain=0;
    for(int pass=0;pass<rounds;pass++) {
        I marginal[E][2][G];
        for(auto &e:marginal)for(auto &s:e)std::fill_n(s,G,2*cap);
        I total=0;
        for(int j=0;j<F;j++) {
            const Face &f=g.face[j];
            I best=INT64_MAX;
            auto shift=[&](int q){
                return f.sign[0]*delta[f.e[0]][q/(G*G)]+f.sign[1]*delta[f.e[1]][q/G%G]+f.sign[2]*delta[f.e[2]][q%G];
            };
            auto cost=[&](const Node &p){
                I s=shift(p.a);
                if(p.b<0)return p.value+s;
                I diff=shift(p.b)-s;
                return p.value+s+I((Wide(diff)*(p.w+(diff<0)))>>16);
            };
            for(auto &p:active[j])best=std::min<I>(best,cost(p));
            assert(-3*cap-10<=best && best<=3*cap);
            total+=best;
            for(auto &p:active[j]){
                I diff=cost(p)-best;
                if(diff>=2*cap)continue;
                int q=p.w<32768?p.a:p.b;
                int indices[3]={q/(G*G),q/G%G,q%G};
                for(int l=0;l<3;l++){
                    auto &v=marginal[f.e[l]][f.sign[l]<0][indices[l]];
                    v=std::min(v,diff);
                }
            }
        }
        gain=std::max(gain,total);
        for(int i=0;i<E;i++)for(int k=0;k<G;k++) {
            I step=(marginal[i][1][k]-marginal[i][0][k])/4;
            delta[i][k]=std::clamp(delta[i][k]+step,-cap,cap);
        }
    }
    return gain;
}
