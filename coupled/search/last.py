"""The remaining complete successful unmarked proposals."""

from collect import take, menu, here
import assemble


def gather():
    skip = set()
    for path in [here / "w4.xz", here / "exact.xz", here.parent / "prune/excluded.xz"]:
        skip.update((j, i) for j, i, *_ in assemble.items(path))
    out = []
    for j, i in menu():
        if (j, i) in skip:
            continue
        row = take(j, i)
        if row:
            out.append(row)
    print([(a[0], a[1]) for a in out], flush=True)
    assemble.save(here / "last.xz", out)


if __name__ == "__main__":
    gather()
