"""Step 6.3. The 55 boxes are covered by the cells and their images, with rational numbers.

    python3 cover.py [--words]

Let D be the box of envelope.json. The program checks that D is mapped to itself by the eight relabellings, that every
row lies in D and agrees with its contact word, and that every row is covered by images of the cells of cells.json under
the relabellings. In a row with the flag half the products at the crossing are at most .5. A box is covered if it lies in
one image. Otherwise it is cut at a face of an image, and both parts are treated in the same way.

--words tests a stronger statement: the individual intervals of a row are not needed. For each of the 64 contact words the
box of all products in D is tested in which the 54 common pairs are contacts, the 150 other fixed pairs are no contacts, the
six diagonals agree with the word, and both products at a crossing are at most .5."""
import itertools
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).resolve().parent
pairs = list(itertools.combinations(range(21), 2))
CUT, HALF, UNIT = Q(44, 100), Q(1, 2), 10**6
envelope = json.loads((here / 'envelope.json').read_text())
rows = json.loads((here / 'rows.json').read_text())
cells = json.loads((here / 'cells.json').read_text())
relabellings, diagonals = envelope['permutations'], [tuple(e) for e in rows['diagonals']]
D = {e: (Q(a, UNIT), Q(b, UNIT)) for e, (a, b) in zip(pairs, envelope['intervals'], strict=True)}


def move(p, e):
    return tuple(sorted((p[e[0]], p[e[1]])))


def images():
    """The boxes of the cells under the relabellings, as lists of the restricted pairs."""
    out = []
    for c in cells:
        box = {tuple(map(int, k.split(','))): (Q(a), Q(b)) for k, (a, b) in c['box'].items()}
        full = {}  # the intervals of a cell are meant for all its permutations
        for p in c['permutations']:
            for e, (a, b) in box.items():
                x = full.get(move(p, e), (Q(-1), Q(1)))
                full[move(p, e)] = max(x[0], a), min(x[1], b)
        for p in relabellings:
            image = {move(p, e): v for e, v in full.items()}
            if (c['name'], image) not in out:
                out.append((c['name'], image))
    return out


CELLS = images()


def covered(b, names, depth=0):
    if any(l > h for l, h in b.values()):
        return True
    best = None
    for name, image in CELLS:
        out = [(e, l, h) for e, (l, h) in image.items() if b[e][0] < l or b[e][1] > h]
        if not out:
            names.add(name)
            return True
        if all(b[e][0] < h and b[e][1] > l for e, l, h in out) and (best is None or len(out) < len(best)):
            best = out
    if best is None or depth > 14:
        return False
    e, l, h = best[0]
    cut = l if b[e][0] < l else h
    return all(covered({**b, e: part}, names, depth + 1) for part in ((b[e][0], cut), (cut, b[e][1])))


def halved(b, word):
    for k in (0, 2, 4):
        if word[k:k + 2] == '11':
            for e in diagonals[k:k + 2]:
                b[e] = b[e][0], min(b[e][1], HALF)
    return b


def main():
    assert len({tuple(p) for p in relabellings}) == 8 and diagonals == [(1, 5), (0, 2), (7, 16), (11, 17), (16, 20), (17, 19)]
    for p in relabellings:
        assert sorted(p) == list(range(21)) and all(D[move(p, e)] == D[e] for e in pairs)
    used, always, never = {}, set(pairs), set(pairs)
    for r in rows['rows']:
        b = {e: (Q(l, UNIT), Q(h, UNIT)) for e, (l, h) in zip(pairs, r['intervals'], strict=True)}
        assert all(D[e][0] <= l < h <= D[e][1] for e, (l, h) in b.items())
        for e, w in zip(diagonals, r['contacts'], strict=True):
            assert b[e][0] >= CUT if w == '1' else w == '0' and b[e][1] <= CUT
        always &= {e for e in pairs if b[e][0] >= CUT}
        never &= {e for e in pairs if b[e][1] <= CUT}
        names = set()
        assert covered(halved(b, r['contacts']) if r['half'] else b, names), ('not covered', r['case'], r['index'])
        used.setdefault(' + '.join(sorted(names)), []).append('%d/%d' % (r['case'], r['index']))
    for k, v in sorted(used.items()):
        print(k, ':', *v)
    assert len(rows['rows']) == 55 and len(always) == 54 and len(never) == 150
    print('PASS the 55 boxes are covered')
    if '--words' in sys.argv:
        good = []
        for word in map(''.join, itertools.product('01', repeat=6)):
            contacts = always | {e for e, w in zip(diagonals, word) if w == '1'}
            b = {e: (max(l, CUT), h) if e in contacts else (l, min(h, CUT)) for e, (l, h) in D.items()}
            if covered(halved(b, word), set()):
                good.append(word)
        words = {r['contacts'] for r in rows['rows']}
        assert words <= set(good)
        print(f'PASS {len(good)} of 64 contact words are covered, among them the {len(words)} words of the rows')


if __name__ == '__main__':
    main()
