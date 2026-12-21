"""Deliberately damage certificates and confirm that they fail verification.

Run from any directory with python3 -I -B regression.py.
All inputs are generated in memory. The shipped tables stay unchanged.
"""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay
from replay import data, region
from seventh import admission

if not __debug__:
    raise RuntimeError("Enable assertions.")


def reject(name, fn, *args):
    try:
        fn(*args)
    except (AssertionError, KeyError, ValueError, StopIteration):
        print("Rejected", name)
        return
    raise AssertionError("Incorrectly accepted "+name)


def run(exe):
    r = 8
    start = data.starts()[r]
    rows = data.affine_rows(r)
    row = [r]+[v for digits in rows for pair in digits for v in pair]
    tree = replay.produce(exe, "tail", row, start)

    def check(blob):
        return region.verify(BytesIO(blob), (600,r), rows, start, r, True)

    assert check(tree)[4] > 0
    lines = tree.splitlines(keepends=True)
    assert b"".join(lines)==tree

    def change(code, f):
        z = list(lines)
        j = next(i for i,t in enumerate(z) if t.startswith(code))
        z[j] = f(z[j])
        return b"".join(z)

    reject("missing last leaf", check, b"".join(lines[:-1]))
    reject("extra leaf", check, tree+b"X\n")
    reject("wrong progression", check, change(b"B ",lambda x:b"B 9 "+x.split(b" ",2)[2]))
    reject("invalid split", check, change(b"C ",lambda _:b"C 0 1 0 0\n"))
    reject("invalid propagation", check, change(b"~",lambda _:b"~\0\0\n"))
    reject("invalid copy count", check, change(b"W ",lambda _:b"W 0 0 0 0 0 0 0\n"))
    reject("false collision", check, change(b"W ",lambda _:b"W 1 0 0 0 0 0 1000000\n"))
    reject("false parity", check, change(b"P ",lambda _:b"P 1 2\n"))
    reject("false emptiness", check, change(b"W ",lambda _:b"X\n"))
    changed = list(rows)
    changed[-1] = tuple((a+int(j==0),b) for j,(a,b) in enumerate(rows[-1]))
    reject("wrong slope", region.verify, BytesIO(tree), (600,r), tuple(changed), start, r, True)
    reject("wrong starting point", region.verify, BytesIO(tree), (600,r), rows, start-1, r, True)

    # The checker also demands the correct endpoint at an individual order.
    exc = data.corrections()
    h = 94
    w = data.terms(h,exc)
    f = replay.produce(exe,"finite",(h,*w))
    assert region.verify(BytesIO(f), (0,h), replay.constant_rows(w),0,h,False)[2]>0
    reject("wrong order", region.verify, BytesIO(f), (0,h), replay.constant_rows(w),0,h+1,False)
    # This is an actual, excluded predecessor, in contrast to the valid w[-1].
    assert admission.forbidden(w[:-1], h, w[-1]-1)
    assert not admission.forbidden(w[:-1], h, w[-1])
    print("Valid trees accepted. All 12 damaged inputs rejected.")


if __name__=="__main__":
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"produce"
        replay.compile_program(exe)
        run(exe)
