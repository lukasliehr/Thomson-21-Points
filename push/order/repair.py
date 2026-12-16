"""When a reduced face search keeps losing its anchor, shorten the refresh period."""
from pathlib import Path
src=Path('optimize.cpp').read_text()
src=src.replace('int begin=0,end=0;', 'int begin=0,end=0,last=0,refresh=3;')
src=src.replace('it%period==0','it-last>=refresh')
src=src.replace('if(score>anchor){save=x;anchor=score;}','last=it; if(score>anchor){save=x;anchor=score;if(refresh<period)refresh++;}')
src=src.replace('if(score<anchor-1.0 && it>period){','if(score<anchor-.15 && refresh>1){ refresh=std::max(1,refresh/2);')
src=src.replace('rate=config[6];\n                }','rate=config[6]*.3;\n                }')
Path('repair.cpp').write_text(src)
Path('repairfit.py').write_text(Path('fast.py').read_text().replace('opt.so','repair.so'))
