"""Denser proposals near the cap boundary. Acceptance unchanged."""
from pathlib import Path
src=Path('optimize.cpp').read_text()
assert '.299+.1409999' in src and 'init(18,96)' in src
src=src.replace('.299+.1409999','.3007+.1392999').replace('init(18,96)','init(22,120)')
src=src.replace('0.-1e-8','config[11]-1e-8')
Path('fine.cpp').write_text(src)
Path('fit.py').write_text(Path('fast.py').read_text().replace('opt.so','fine.so'))
