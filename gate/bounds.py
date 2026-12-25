"""Checked thresholds in millionths. Importing this module needs only Python."""
import json
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent

def limits():
    return json.loads((here/'bounds.json').read_text())

def strongest():
    """Return {unordered_pair: floor_in_millionths} for the 24 spokes."""
    return {(i,j):v for i,j,v in limits()['spokes']}

def check():
    if __package__:
        from .spokes import tests,groups,edges
    else:
        from spokes import tests,groups,edges
    floors=tests[-1][1]
    lower={e:L for G,L in zip(groups[:4],floors,strict=True) for e in G}
    assert limits()==dict(scale=10**6,aligned=244990,gram=646200,projector=47200,aggregate=14400,
                          floors=floors,representatives=[list(e) for e in edges],
                          spokes=[[i,j,lower[i,j]] for i,j in sorted(lower)])
    assert strongest()==lower and len(lower)==24
    print('PASS. Exported entry limits and 24 spoke floors agree with the checks.')

if __name__=='__main__':check()
