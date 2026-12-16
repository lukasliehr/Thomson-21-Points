"""Generate the low-rank L-BFGS and integer minima kernels from the original N16 files.
Compile on the remote host. The extra sixth degree has rank four.
"""
from pathlib import Path
import subprocess as sp
import sys
n,d=map(int,sys.argv[1:3])
kind='fast' if 'fast' in sys.argv else 'quick' if 'quick' in sys.argv else 'stable'
assert n in (16,17,18,21) and d in (5,6)
target=f'lib{n}_{d}_{kind}'
cpp=Path('fast16.cpp').read_text()
cpp=cpp.replace('K=5, N=16',f'K={d}, N={n}')
cpp=cpp.replace('double x[6]','double x[K+1]')
cpp=cpp.replace('pairs[120]', 'pairs[N*(N-1)/2]').replace('p<120','p<N*(N-1)/2')
cpp=cpp.replace('92.911655303',{21:'167.6416224',16:'92.911655303',17:'106.050404829',18:'120.084467448'}[n])
if d==6:
    cpp=cpp.replace('19,21}', '19,21,25}').replace('x[5]*a[4];','x[5]*a[4]+x[6]*a[5];')
    cpp=cpp.replace('.207,.098}', '.207,.098,.049}').replace('.025,.009}', '.025,.009,.006}')
# Raise the early-exit margin to avoid spurious branches on almost-accepted rounded factors.
cpp=cpp.replace('-.0019;', '-.00300;')
chk=Path('minimum16.cpp').read_text()
chk=chk.replace('[16]', f'[{n}]').replace('i<16','i<'+str(n)).replace('j<16','j<'+str(n))
chk=chk.replace('ranks[l]>16','ranks[l]>'+str(n)).replace('packed+=32','packed+='+str(2*n)).replace('packed,32','packed,'+str(2*n))
Path(target+'.cpp').write_text(cpp+'\n'+chk)
sp.run(['g++','-DSUBDIVIDE' if kind!='fast' else '-DNDEBUG','-Ofast' if kind=='quick' else '-O3','-march=native','-funroll-loops','-std=c++20','-fPIC','-shared',target+'.cpp','-o',target+'.so'],check=True)
