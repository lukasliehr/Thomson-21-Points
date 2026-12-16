"""Export eight directed bounds per face instead of taking their minimum immediately."""
from pathlib import Path
src=Path('../tail')
t=(src/'verify.cpp').read_text()
t=t.replace('static I face_min(','''static I costs[F][8];
static int nf;
static I face_min(''')
t=t.replace('    I best=INT64_MAX;\n    values.resize','''    auto &price=costs[nf++];
    for(auto &v:price)v=INT64_MAX;
    auto tag=[n](int q){
        return tb.rad[18][q/(n*n)].tag+2*tb.rad[18][(q/n)%n].tag+4*tb.rad[18][q%n].tag;
    };
    values.resize''')
t=t.replace('if(allowed[q]==1)best=std::min(best,values[q]);','if(allowed[q]==1){auto &best=price[tag(q)];best=std::min(best,values[q]);}')
t=t.replace('I a=values[k.i],b=values[k.j];','I a=values[k.i],b=values[k.j];assert(tag(k.i)==tag(k.j));auto &best=price[tag(k.i)];')
t=t.replace('assert(best<INT64_MAX);return best;','''assert(price[7]==INT64_MAX);
    for(int j=0;j<7;j++)assert(price[j]<INT64_MAX);
    return *std::min_element(price,price+8);''')
t=t.replace('    broad::Graph g(key);return broad::score(g,x);','    broad::nf=0;broad::Graph g(key);return broad::score(g,x);')
t+='\nextern "C" void export_table(int64_t *v){assert(broad::nf==38);std::memcpy(v,broad::costs,sizeof(broad::costs));}\n'
Path('verify.cpp').write_text(t)
t=(src/'optimize.cpp').read_text()
t=t.replace('static Grid grids[5];','static Grid grids[5];static int status[E];')
t=t.replace('he[e][j]=.5*z[g.edge[e].p].eval(grid->axial[j]);','he[e][j]=.5*z[g.edge[e].p].eval(grid->axial[j])+((status[e] && (grid->axial[j].t<.44)!=(status[e]==2))?4:0);')
t+='\nextern "C" void fix(const int *s){std::memcpy(broad::status,s,sizeof(broad::status));}\n'
Path('optimize.cpp').write_text(t)
