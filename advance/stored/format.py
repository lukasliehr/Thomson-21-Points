"""Storage of the integer vectors for the short comparisons (see README.md).

A file holds one block (or several) of at most 4096 families.  A block is, all numbers little-endian:
    u32 count N, u32 width w of a stored number in bytes (2 or 4)
    N x 37 bytes    graph6 records (36 characters and a newline)
    N bytes         nodes n per axis of the table that the comparison uses (24, 36, 60 or 96)
    N bytes         fractional bits q of the stored numbers
    w times 1220 x N bytes: first the lowest bytes of all numbers, coordinate by coordinate, then the next bytes, and so on
The stored number v is a signed integer of w bytes.  The vector for advance/middle/verify.cpp is x = v * 2^(24-q).
The file is compressed with xz."""
import lzma, struct
import numpy as np
NV = 1220
FILTERS = [{"id": lzma.FILTER_LZMA2, "preset": 9 | lzma.PRESET_EXTREME, "lc": 0, "lp": 0, "pb": 0, "dict_size": 1 << 24}]


def encode(rows, nodes, bits, v):
    v = np.asarray(v); w = v.dtype.itemsize; assert v.dtype in (np.int16, np.int32) and v.shape == (len(rows), NV) and rows.shape == (len(rows), 37)
    a = np.frombuffer(v.T.astype("<i%d" % w).tobytes(), "u1").reshape(NV, len(rows), w)
    return struct.pack("<II", len(rows), w) + rows.astype("u1").tobytes() + nodes.astype("u1").tobytes() + bits.astype("u1").tobytes() + b"".join(a[:, :, k].tobytes() for k in range(w))


def compress(blocks, path):
    with open(path, "wb") as f:
        f.write(lzma.compress(b"".join(blocks), format=lzma.FORMAT_XZ, check=lzma.CHECK_SHA256, filters=FILTERS))


def blocks(path):
    """yields (rows, nodes, bits, x) with x the int32 vectors for the checker"""
    with lzma.open(path) as f:
        while True:
            h = f.read(8)
            if not h:
                return
            assert len(h) == 8; n, w = struct.unpack("<II", h); assert 0 < n <= 4096 and w in (2, 4); size = n * (37 + 2 + w * NV)
            b = f.read(size); assert len(b) == size
            rows = np.frombuffer(b, "u1", 37 * n).reshape(n, 37); p = 37 * n
            nodes = np.frombuffer(b, "u1", n, p); bits = np.frombuffer(b, "u1", n, p + n); p += 2 * n
            v = np.ascontiguousarray(np.frombuffer(b, "u1", w * NV * n, p).reshape(w, NV, n).transpose(2, 1, 0)).view("<i%d" % w)[:, :, 0].astype(np.int64)
            assert np.all(bits <= 24) and np.all((rows[:, 0] == 84) & (rows[:, 36] == 10))
            x = v * (1 << (24 - bits.astype(np.int64)))[:, None]
            assert np.abs(x).max() < 1 << 31
            yield rows, nodes, bits, np.ascontiguousarray(x, dtype=np.int32)
