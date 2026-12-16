from pathlib import Path
src=Path('marked.cpp').read_text()
assert 'static int markedEdge=-1;' in src
src=src.replace('static int markedEdge=-1;','static int markedEdge=-1;static int forbid[210];')
src=src.replace('if(markedEdge>=0 && p==g.edge[markedEdge].opp && !v[l].tag)continue;','''if(markedEdge>=0 && p==g.edge[markedEdge].opp && !v[l].tag)continue;
            if(ij.edge<0 && forbid[p] && v[l].tag)continue;''')
assert 'forbid[p]' in src
src+='\nextern "C" void setforbid(const int* p){std::memcpy(broad::forbid,p,sizeof broad::forbid);}\n'
Path('extra.cpp').write_text(src)
