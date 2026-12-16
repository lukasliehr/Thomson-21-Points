from pathlib import Path
s=Path('verify.cpp').read_text()
assert 'static I costs[F][8];' in s
s=s.replace('static I costs[F][8];','static I costs[F][8];static int markedEdge=-1;')
s=s.replace('I value=price*v[l].tag*QP-loss,err=0;', '''if(markedEdge>=0 && p==g.edge[markedEdge].opp && !v[l].tag)continue;
            I value=price*v[l].tag*QP-loss,err=0;''')
s=s.replace('if(ij.edge<0)total+=best;', 'if(ij.edge<0){assert(best<INT64_MAX);total+=best;}')
assert 'markedEdge].opp' in s and 'assert(best<INT64_MAX)' in s
s+='\nextern "C" void setmark(int e){assert(e>=-1 && e<57);broad::markedEdge=e;}\n'
Path('marked.cpp').write_text(s)
