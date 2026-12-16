"""Install a single conditional omitted-diagonal comparison."""
from pathlib import Path
src=Path('verify.cpp').read_text()
assert '1334' not in src or 'NV+2*E' in src
src=src.replace('static I costs[F][8];','static I costs[F][8];static int markedEdge=-1;')
src=src.replace('I value=price*v[l].tag*QP-loss,err=0;', '''if(markedEdge>=0 && p==g.edge[markedEdge].opp && !v[l].tag)continue;
            I value=price*v[l].tag*QP-loss,err=0;''')
src=src.replace('if(ij.edge<0)total+=best;', 'if(ij.edge<0){assert(best<INT64_MAX);total+=best;}')
assert 'markedEdge].opp' in src and 'assert(best<INT64_MAX)' in src
src+='\nextern "C" void setmark(int e){assert(e>=-1 && e<57);broad::markedEdge=e;}\n'
Path('marked.cpp').write_text(src)
if Path('cap.cpp').exists():
    s=Path('cap.cpp').read_text()
    s=s.replace('static int status[E];','static int status[E];static int target=-1;')
    s=s.replace('double y[MAXM],price=(MR+pr[t.i]+pr[t.j]);','''double y[MAXM],price=(MR+pr[t.i]+pr[t.j]);
            if(target>=0 && p==g.edge[target].opp){price-=4.;total+=4.;raw+=4.;}''')
    s+='\nextern "C" void setmark(int e){broad::target=e;}\n'
    Path('mopt.cpp').write_text(s)
