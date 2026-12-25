// Coefficients multiply 1,t,t^2,g,tg,g^2,tg^2,t^2g^2,t^2g with g=(2-2t)^(-3/2).
struct Law {
    D c[9];
    D val(D t) const {
        D a=inv(root(2-2*t)),g=a*sq(a);
        return c[0]+t*(c[1]+t*c[2])+g*(c[3]+t*(c[4]+t*c[8]))+sq(g)*(c[5]+t*(c[6]+t*c[7]));
    }
    D deriv2(D t) const {
        D a=inv(root(2-2*t)),u=sq(a),g=a*u;
        D p=c[3]+t*(c[4]+t*c[8]),q=c[5]+t*(c[6]+t*c[7]);
        return 2*c[2]+g*(2*c[8]+6*u*(c[4]+2*t*c[8])+15*sq(u)*p)
                  +sq(g)*(2*c[7]+12*u*(c[6]+2*t*c[7])+48*sq(u)*q);
    }
    void charge(D h, D x) {
        c[0]-=h*sq(x);
        c[1]+=2*h*x;
        c[2]-=h;
    }
};
static Law terms[P];
static int pair_index(int x,int y) {
    assert(x>=0 && y>=0 && x<N && y<N && x!=y);
    if(x>y)std::swap(x,y);
    return x*(2*N-x-1)/2+y-x-1;
}
extern "C" void price(const int64_t *z) {
    assert(fegetround()==FE_TONEAREST);
    D centers[P];
    for(int k=0;k<P;k++) {
        centers[k]=double(*z++)*0x1p-34;
        assert(centers[k].l>=-1 && centers[k].h<=.8);
        terms[k]=Law{};
    }
    int n=int(*z++);
    assert(n>=0 && n<=64);
    for(int i=0;i<n;i++) {
        int x=int(*z++), y=int(*z++);
        double r=double(*z++)*0x1p-34,h=.5*std::abs(r);
        int w=pair_index(x,y);
        D q=centers[w];
        terms[w].c[3]+=r;terms[w].c[8]-=r;
        for(int k=0;k<N;k++)if(k!=x && k!=y) {
            int u=pair_index(y,k),v=pair_index(x,k);
            D U=centers[u],V=centers[v],a=inv(root(2-2*V)),G=a*sq(a);
            D l=double(*z++)*0x1p-24,m=double(*z++)*0x1p-24;
            assert(l.l>0 && m.l>0);
            auto &b=terms[v].c;
            b[3]+=r*U;
            b[4]-=r*q;
            terms[u].c[1]+=r*G;
            terms[u].c[0]-=r*G*U;
            terms[w].c[1]-=r*V*G;
            terms[w].c[0]+=r*V*G*q;
            terms[u].charge(h*inv(l),U);
            terms[w].charge(h*inv(m),q);
            b[0]-=h*sq(G)*(l+m*sq(V));
            b[3]+=2*h*G*l;
            b[4]+=2*h*m*V*G;
            b[5]-=h*l;
            b[7]-=h*m;
        }
    }
}
extern "C" void sample(int k,double t,double *v) {
    assert(k>=0 && k<P);
    D x=terms[k].val(D(t)),y=terms[k].deriv2(D(t));
    v[0]=x.l;v[1]=x.h;v[2]=y.l;v[3]=y.h;
}
