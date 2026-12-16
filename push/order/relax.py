"""Continuation from small diagonal coefficients. No change to acceptance."""
from pathlib import Path
src=Path('optimize.cpp').read_text()
src=src.replace('?.76:0.', '?.28:0.').replace('scale[DL+i]=.55;', 'scale[DL+i]=.24;').replace('x[DL+i]=.28','x[DL+i]=.35').replace('x[OR+i]=.24','x[OR+i]=.3')
src=src.replace('score<anchor-1.0','score<anchor-.15')
Path('relax.cpp').write_text(src)
Path('relaxfit.py').write_text(Path('fast.py').read_text().replace('opt.so','relax.so'))
