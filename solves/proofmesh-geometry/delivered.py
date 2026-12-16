"""Independent binary PLY measurement of the two samples in DeliveredBytes.lean."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import re
import struct


HEADER = (b"ply\nformat binary_little_endian 1.0\ncomment Created in Blender version 5.3.0\n"
          b"element vertex 4\nproperty float x\nproperty float y\nproperty float z\n"
          b"element face 4\nproperty list uchar uint vertex_indices\nend_header\n")
FACES = [(0,2,1),(0,1,3),(0,3,2),(1,2,3)]
DIGESTS = {
    "control": "eeba1fb0385dfc27302fe40ea90a073d0438cc0da9f189213b87accd6c470471",
    "translated": "b8157bb8eccf3dfc03d739f397c24472e8546451e505c9075b95e34c3c035058",
}


def require(test):
    if not test:
        raise ValueError("unexpected sample")


def decode(data):
    require(data.startswith(HEADER) and len(data) == len(HEADER)+48+52)
    body = data[len(HEADER):]
    points = [tuple(F(x) for x in row) for row in struct.iter_unpack("<3f",body[:48])]
    indices = []
    for n,a,b,c in struct.iter_unpack("<B3I",body[48:]):
        require(n == 3 and max(a,b,c) < 4 and len({a,b,c}) == 3)
        indices.append((a,b,c))
    require(indices == FACES)
    return points


def cross(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def measure(points):
    total = F(0)
    flat = []
    for i,(a,b,c) in enumerate(FACES):
        u,v,w = points[a],points[b],points[c]
        normal = cross(diff(v,u),diff(w,u))
        if not any(normal):
            flat.append(i)
        total += sum(x*y for x,y in zip(u,normal))
    return total/6, flat


def vertices(x,edge):
    return [(x,0,0),(x+edge,0,0),(x,1,0),(x,0,1)]


def check():
    source = Path(__file__).with_name("DeliveredBytes.lean").read_text(encoding="utf8")
    edge = F(1,2**30)
    for name,digest in DIGESTS.items():
        text, = re.findall(r"^def "+name+r"Bytes : List Nat := (\[[0-9,]+\])$",source,re.M)
        data = bytes(json.loads(text))
        require(sha256(data).hexdigest() == digest)
        translated = name == "translated"
        x = int(translated)
        before = vertices(x,edge)
        after = decode(data)
        require(measure(before) == (F(1,6442450944), []))
        require(after == vertices(x,0 if translated else edge))
        require(measure(after) == ((F(0), [0,1]) if translated else measure(before)))
        print(name, len(data), "bytes. Signed volume and flat faces", *measure(after))
        mark = len(HEADER)+48
        cases = [data[1:], data[:-1], data+b"\0",
                 data[:mark]+b"\4"+data[mark+1:],
                 data[:mark+1]+b"\5"+data[mark+2:],
                 data[:mark+1]+b"\2"+data[mark+2:]]
        for corrupted in cases:
            try:
                decode(corrupted)
            except ValueError:
                continue
            raise ValueError("invalid shape accepted")
    # At one, half a binary32 step is 2^-24. These small dyadics are
    # representable as binary64 before conversion.
    for n in range(1,53):
        x = F(1)+F(1,2**n)
        y, = struct.unpack("<f",struct.pack("<f",float(x)))
        require((y == 1) == (n >= 24))
    print("Both digests match. Twelve malformed inputs rejected. Spacing checks passed.")


if __name__ == "__main__":
    check()
