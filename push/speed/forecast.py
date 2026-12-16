"""Planning calculation using disjoint strata, not an upper bound or a statistical interval."""
from pathlib import Path
from collections import Counter
import math
base=Path(__file__).resolve().parents[1]
def rows(f):return (base/f).read_bytes().splitlines(keepends=True)
def tier(row):
    d=[0]*21
    for i in range(21):
        for j in range(i):
            q=i*(i-1)//2+j
            if (row[1+q//6]-63)>>(5-q%6)&1:d[i]+=1;d[j]+=1
    return 'max8' if max(d)==8 else ('1' if max(d)==7 and d.count(7)==1 else ('2+' if max(d)==7 else 'six'))
test=rows('batch/union.g6')
testset=set(test)
N={'2+':3149774-18337,'max8':33205663}
n={'2+':17622-105,'max8':193830}
def measure(stream):
    c=Counter(tier(r)for r in stream if r in testset)
    print(c)
    return sum(N[t]*c[t]/n[t]for t in N)
T3=measure(test)
D=measure(rows('order/direct.g6'))
assert set(rows('order/pass10.g6'))<=set(rows('order/direct.g6'))
print('Number of post-3 inputs for direct test %.1f, after direct %.1f'%(T3,D))
core=sum(N.values())*(1298.042+417.502)/140381/3600
direct=T3*.905338/3600
print('Stage 1-3 CPU hours using quick test %.3f plus direct comparisons %.3f'%(core,direct))
for ratio in (1,3):
    left=ratio*D
    for s in (6,8,10,12,16,20,24,32):
        h=(core+direct)/s
        room=(22-h)*s*3600/left
        print('Estimated remaining x %d. Effective CPU %2d   bulk wall h %5.2f  CPU s per post-direct case %7.1f'%(ratio,s,h,room))
import re
r=(base/'speed/retimed_shell.log').read_text()
m=re.findall(r'CPU search ([.0-9]+) check ([.0-9]+) wall',r)
assert len(m)==12 and 'PASS fresh' in r
elapsed=122.541
eff=sum(float(a)+float(b)for a,b in m)/elapsed
proj=sum(N.values())*elapsed/140381/3600
print('Lighter-load repeat, effective CPUs %.3f, throughput %.1f/s, stages 1-3 %.3f wall h, plus direct %.3f h, total %.3f h'%(eff,140381/elapsed,proj,direct/eff,proj+direct/eff))
print('Heavier-load run plus direct, total %.3f wall h'%((core+direct)/(1715.544/285.781)))
for s in (eff,16,20,24,32):
    left=24-2-(core+direct)/s
    per=(left*s*3600-3*D*60)/145
    print('effective CPU %.3f, wall left %.3f h, after reserving 3 x 1788 x 60 CPU seconds %.1f CPU seconds per low-degree family'%(s,left,per))
