"""Generate optional reinforced broad-domain sources. Baseline stages remain unchanged."""
from pathlib import Path
import shutil
T=Path('enhanced'); T.mkdir(exist_ok=True)
for f in ['graph.hpp','verify.cpp','optimize.cpp','tables.py','boundary.py','bench.py','fast.py','build.sh']:
    src=Path(f).read_text()
    if f=='graph.hpp':
        src=src.replace('++p.nopp;p.typ=9+p.c;\n        }','''++p.nopp;p.typ=9+p.c;
        }
        // A nonedge with an isolated common neighbor is below .398.
        // Using just one common neighbor for its lower bound is safe.
        for(auto &p:pair)if(p.nopp && p.c>=3){
            unsigned bits=a[p.i]&a[p.j];
            for(unsigned k=bits;k;k&=k-1)if(!(bits&a[__builtin_ctz(k)])){
                p.typ=1;break;
            }
        }''')
    elif f=='tables.py':
        src=src.replace('Q(5,100) if not c else (Q(40,100) if c==1 else CUT if c<9 else Q(583,1000))','Q(20 if c==0 else 398 if c==1 else 351 if c==2 else 325 if c<9 else 546,1000)')
        src=src.replace('c>=11 and c<18','(c==1 or (c>=11 and c<18))')
    elif f=='optimize.cpp':
        src=src.replace('c==0?.05:c==1?.40:c<9?.44:.583','c==0?.02:c==1?.398:c==2?.351:c<9?.325:.546')
        src=src.replace('if(typ>=11 && typ<18)','if(typ==1 || (typ>=11 && typ<18))')
    (T/f).write_text(src)
