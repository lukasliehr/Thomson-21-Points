// Product intervals have already been enlarged to the enclosing table nodes.
static int32_t ranges[P][2];
static std::vector<std::array<int32_t,3>> taper;
static void shape() {
    // Replace R on strong edges by R max(0,(.59-t)/.15)^2.
    // Both sides of the contact threshold have their own endpoint.
    assert(tb.n==G && tb.m==(G==96?640:768));
    constexpr I D=1000*strong_steps, loss=(40*352*352*QP+8*D*D-1)/(8*D*D);
    taper.resize(G*G*G);
    for(int q=0;q<G*G*G;q++) {
        const int ijk[3]={q/(G*G),(q/G)%G,q%G};
        for(int a=0;a<3;a++) {
            int k=ijk[a];
            if(k<W) {
                // A product of two linear interpolants differs from the linear
                // interpolant of the product by -s(1-s) times both increments.
                I r=extra[q].val[a], adj=0;
                for(int sign:{-1,1})if(k+sign>=0 && k+sign<W)
                    adj=std::max(adj,std::abs(I(extra[q+sign*(a==0?G*G:a==1?G:1)].val[a])-r));
                I z=(r*(weak_steps-k)*4-adj)/(4*weak_steps)-1;
                assert(std::abs(z)<4*QP);
                taper[q][a]=int32_t(z);
                continue;
            }
            I z=std::max(I(0),150*strong_steps-352*I(k-W)),d=150*strong_steps;
            I v=I(extra[q].val[3+a])*z*z/(d*d)-1;
            if(440*strong_steps+352*(k-W-1)<590*strong_steps)v-=loss;
            assert(std::abs(v)<4*QP);
            extra[q].val[3+a]=int32_t(v);
        }
    }
}
static I minimum(const Graph &g,const Face &face,const int32_t *c,const I h[3][MAX_N]) {
    const auto *a=ranges[g.edge[face.e[0]].p];
    const auto *b=ranges[g.edge[face.e[1]].p];
    const auto *d=ranges[g.edge[face.e[2]].p];
    I best=INT64_MAX;
    int face_id=int(&face-g.face);
    auto &list=active[face_id];
    list.clear();
    const int n=tb.n;
    auto eval=[&](int q,int i,int j,int k)->I{
        const auto &v=tb.nodes[q];
        I y=h[0][i]+h[1][j]+h[2][k]+dot_face(c,v.v);
        for(int r=0;r<6;r++)y+=I(c[16+r])*extra[q].val[r];
        for(int r=0;r<3;r++)y+=I(c[22+r])*taper[q][r];
        return y;
    };
    for(int i=a[0];i<=a[1];i++)for(int j=b[0];j<=b[1];j++) {
        int weak=(i<W)+(j<W);
        if(weak==2)continue;
        int stop=weak?std::max(W,d[0]):d[0];
        for(int k=stop;k<=d[1];k++) {
            int q=(i*n+j)*n+k;
            if(tb.nodes[q].v[12]<0 || allowed[q]!=1)continue;
            I x=eval(q,i,j,k);
            best=std::min(best,x);
            if(cap && x<=best+6*cap+16)capture(face_id,x,q);
        }
    }
    auto inside=[&](int q) {
        const int i=q/(n*n),j=q/n%n,k=q%n;
        return a[0]<=i && i<=a[1] && b[0]<=j && j<=b[1] && d[0]<=k && k<=d[1]
            && (i<W)+(j<W)+(k<W)<=1 && tb.nodes[q].v[12]>=0;
    };
    auto val=[&](int q){return eval(q,q/(n*n),q/n%n,q%n);};
    for(auto k:crosses)if(inside(k.i) && inside(k.j)){
        I x=val(k.i);
        if(!cap && x>=best)continue;
        I y=val(k.j);
        // If y<x the minimum may move to this segment after the shift.
        I r=x+I((Wide(y-x)*(k.t+(y<x)))>>16);
        best=std::min(best,r);
        if(cap && r<=best+6*cap+16)capture(face_id,r,k.i,k.j,k.t);
    }
    if(cap && best<INT64_MAX) {
        size_t used=0;
        for(auto p:list)if(p.value<=best+6*cap+16) {
            p.value-=best;
            list[used++]=p;
        }
        list.erase(list.begin()+used,list.end());
        assert(!list.empty());
    }
    return best;
}
