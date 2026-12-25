"""Replay exclusion trees for exact contacts. Return original case and representative IDs."""
from pathlib import Path
import hashlib
import json
import lzma
import multiprocessing as mp
import os
import sys
import time

base = Path(__file__).resolve().parent
src = base.parent / 'continuum'
sys.path.insert(0, str(src))
import kernel
import branches
from contacts import inputs, exact, digest


def start():
    groups = inputs()
    active = json.loads((src / 'open_patterns.json').read_text())
    assert set(active) == {'3', '7', '8'}
    for j, (d, b, keys) in groups.items():
        entry = active[str(j)]
        assert entry['record'].encode() + b'\n' == d.row
        assert len(entry['changes']) == {3: 214, 7: 83, 8: 93}[j]
    return groups, active


def verify(path=base / 'excluded.xz'):
    """Assume continuum verification and initialized kernels. Return a set of (case,index)."""
    t0 = time.monotonic()
    groups, active = start()
    branches.domains = {j: r[0] for j, r in groups.items()}
    packet = Path(path).read_bytes()
    obj = json.loads(lzma.decompress(packet))
    print('Archive SHA256', hashlib.sha256(packet).hexdigest())
    seen = set()
    jobs = []
    cuts = []
    for j, i, S, record, h, node in obj:
        assert type(j) == int and j in groups and (j, i) not in seen
        d, b, keys = groups[j]
        assert type(i) == int and 0 <= i < len(active[str(j)]['changes'])
        assert record.encode() + b'\n' == d.row and h == digest(b)
        assert S == active[str(j)]['changes'][i]
        seen.add((j, i))
        count = len(jobs)
        branches.descend(d, exact(d, b, S), node, jobs)
        assert len(jobs) > count
        cuts.append((j, i, count, len(jobs)))
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS', 4))) as team:
        report = []
        for number, result in enumerate(team.imap(branches.charge, jobs, chunksize=1), 1):
            report.append(result)
            if number % 250 == 0:
                print('Checked', number, 'of', len(jobs), 'leaves', flush=True)
    for j, i, l, r in cuts:
        print('PASS', j, i, 'leaves', r-l, 'fine', sum(u[-1] for u in jobs[l:r]),
              'minimum numerator', min(s for s, _ in report[l:r]))
    print('PASS', len(seen), 'exact representatives,', len(jobs), 'integer comparisons,',
          sum(u[-1] for u in jobs), 'fine')
    print('CPU %.2f wall %.2f seconds' % (sum(u for _, u in report), time.monotonic() - t0))
    return seen


if __name__ == '__main__':
    if __package__:
        from .profile_after import profile
        from .rim import check
    else:
        from profile_after import profile
        from rim import check
    kernel.init()
    kernel.init_fine()
    result = profile(verify())
    check()
    text = json.dumps(result, separators=(',', ':')) + '\n'
    path = base / 'remaining.json'
    if '--save' in sys.argv:
        path.write_text(text)
    else:
        assert text == path.read_text()
