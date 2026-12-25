"""Load the two scalar builds using the hash-checked continuum tables."""

import ctypes as ct
from hashlib import sha256
from pathlib import Path
import kernel

here = Path(__file__).resolve().parent
tables = kernel.here / "build"
checks = {
    "tab96-640.bin": "4ee7003aa5b90f2e232b3c50b3ce58dcda7a8385372dba7f378a157199b0672d",
    "bd96.bin": "15c72013f0e92c6cbe24face9152c97bf962e0d886ede75523014d1d879b6503",
    "extra96.bin": "4afc74e445df91ad6d3cbd776f36664394e12ce200252572360fa41ae45f1f44",
    "tab156-768.bin": "b52a437a42ca25384d239e3327cad662581341c2cc780f82c01f206ac00b0a17",
    "bd156.bin": "d35503d099ed82ee5a901596aba3ecf0920d1cca3f7868db91cede781e83202c",
    "extra156.bin": "ca2d185a93609fdd1a0ce85603e8ef2e9bba2d4583a27cbac26f1ab1c01ced9c",
}


def load(n, m, base):
    lib = ct.CDLL(str(here / "build" / f"check{n}.so"))
    for proc, name in [(lib.read_table, f"tab{n}-{m}.bin"),
                       (lib.read_boundary, f"bd{n}.bin"),
                       (lib.read_extra, f"extra{n}.bin")]:
        path = base / name
        assert sha256(path.read_bytes()).hexdigest() == checks[name]
        proc.argtypes = [ct.c_char_p]
        proc.restype = None
        proc(bytes(path))
    lib.price.argtypes = [ct.c_int] * 4
    lib.price.restype = None
    lib.proof.argtypes = [ct.c_void_p] * 3 + [ct.c_int]
    lib.proof.restype = ct.c_int64
    return lib


def initialize():
    kernel.lib = load(96, 640, tables)
    kernel.fine = load(156, 768, tables / "fine")
    kernel.AX_FINE = kernel.axes(156, 768)
