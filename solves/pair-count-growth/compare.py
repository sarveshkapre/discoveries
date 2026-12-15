"""Check a separately obtained OEIS table against a little-endian sequence."""
import gzip
import hashlib
import struct
import sys
from pathlib import Path

def compare(file, table):
    with open(file, 'rb') as stream:
        prefix = stream.read(4000000)
    assert len(prefix) == 4000000
    values = struct.iter_unpack("<I", prefix)
    n = 0
    with gzip.open(table, "rb") as text:
        for _ in range(1000200):
            line = text.readline(256)
            if not line:
                break
            assert len(line) < 256
            line = line.split(b"#", 1)[0].strip()
            if not line:
                continue
            i, y = line.split()
            n += 1
            assert i.isdigit() and y.isdigit() and int(i) == n and int(y) == next(values)[0], n
        assert not text.read(1)
    assert n == 1000000
    print(n, "terms agree with Sean A. Irvine's A399995 table")
    print("Table gzip SHA-256", hashlib.sha256(Path(table).read_bytes()).hexdigest())
    print("First million UInt32 little-endian SHA-256", hashlib.sha256(prefix).hexdigest())

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertion checks must be enabled")
    compare(*sys.argv[1:])
