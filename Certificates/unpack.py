#!/usr/bin/env python3
"""Unpack the data modules of the certificates and compare all Lean modules with the manifest.

    python3 Certificates/unpack.py            unpack every archive below Certificates/, then check all modules
    python3 Certificates/unpack.py --check    only compare the modules with Certificates/MANIFEST.sha256
    python3 Certificates/unpack.py --clean    remove the unpacked modules again

The data modules are stored in the archives `Certificates/<folder>/<family>.tar.xz`. The file `<Name>.lean` of an
archive is the module `T21.<Name>` of the Lake library `T21`, and Lean needs it as `LeanCode/T21/<Name>.lean`;
this program writes these files. The folders and archives only sort the modules, and the name of a module is unique.

`MANIFEST.sha256` lists the SHA-256 of every Lean module of the three libraries (`LeanCode/CAP`,
`LeanCode/CAPNumeral`, `LeanCode/T21`), a data module in its unpacked form, with paths relative to the root of
the repository, in the format of `sha256sum`. The program needs Python 3 and its standard library only. The
option `--jobs N` sets the number of processes (default: all cores).
"""
import argparse
import hashlib
import os
import re
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
MANIFEST = os.path.join(HERE, "MANIFEST.sha256")
TARGET = "LeanCode/T21"


def read_manifest():
    digests = {}
    with open(MANIFEST, encoding="utf-8") as lines:
        for line in lines:
            line = line.rstrip("\n")
            if line:
                digest, path = line.split("  ", 1)
                digests[path] = digest
    return digests


def digest_of_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            block = f.read(1 << 20)
            if not block:
                return h.hexdigest()
            h.update(block)


def archives():
    """The archives below Certificates/, the largest first."""
    found = []
    for folder, _, files in os.walk(HERE):
        found += [os.path.join(folder, name) for name in files if name.endswith(".tar.xz")]
    return sorted(found, key=lambda path: (-os.path.getsize(path), path))


def modules_of(path):
    """Yield the path `LeanCode/T21/<Name>.lean` and the contents of every module of an archive."""
    with tarfile.open(path, "r:xz") as archive:
        for member in archive:
            if not (member.isfile() and re.fullmatch(r"[A-Za-z0-9_]+\.lean", member.name)):
                raise ValueError(f"unexpected entry {member.name!r} in {path}")
            yield TARGET + "/" + member.name, archive.extractfile(member).read()


def unpack_archive(job):
    path, digests = job
    states = []
    for module, data in modules_of(path):
        target = os.path.join(REPO, *module.split("/"))
        digest = digests.get(module)
        if digest is None:
            states.append((module, "NOT IN THE MANIFEST"))
        elif hashlib.sha256(data).hexdigest() != digest:
            states.append((module, "MISMATCH"))
        elif os.path.exists(target) and digest_of_file(target) == digest:
            states.append((module, "kept"))
        else:
            with open(target + ".part", "wb") as f:
                f.write(data)
            os.replace(target + ".part", target)
            states.append((module, "unpacked"))
    return path, states


def clean_archive(path):
    removed = 0
    for module, _ in modules_of(path):
        target = os.path.join(REPO, *module.split("/"))
        if os.path.exists(target):
            os.remove(target)
            removed += 1
    return removed


def check_one(job):
    module, digest = job
    target = os.path.join(REPO, *module.split("/"))
    if not os.path.exists(target):
        return module, "MISSING"
    return module, "ok" if digest_of_file(target) == digest else "MISMATCH"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="only compare the modules with the manifest")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked modules")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = parser.parse_args()

    manifest = read_manifest()
    packed = archives()
    bad = []
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        if args.clean:
            print(f"removed {sum(pool.map(clean_archive, packed))} unpacked modules")
            return 0
        if not args.check:
            os.makedirs(os.path.join(REPO, *TARGET.split("/")), exist_ok=True)
            counts = {}
            for path, states in pool.map(unpack_archive, [(path, manifest) for path in packed]):
                print(f"  {os.path.relpath(path, HERE)}: {len(states)} data modules", flush=True)
                for module, state in states:
                    counts[state] = counts.get(state, 0) + 1
                    if state not in ("kept", "unpacked"):
                        bad.append((module, state))
            print("data modules: " + ", ".join(f"{n} {state}" for state, n in sorted(counts.items())))
        agree = 0
        for module, state in pool.map(check_one, sorted(manifest.items()), chunksize=8):
            if state == "ok":
                agree += 1
            else:
                bad.append((module, state))
    print(f"modules of the manifest: {len(manifest)}; with the digest of the manifest: {agree}")
    for module, state in bad[:20]:
        print(f"  {state}: {module}", file=sys.stderr)
    if bad:
        print(f"FAILED: {len(bad)} modules are missing or differ from the manifest", file=sys.stderr)
        return 1
    print("all modules agree with the manifest")
    return 0


if __name__ == "__main__":
    sys.exit(main())
