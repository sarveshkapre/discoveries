"""Cross-check the fold and count recursion on tiny directly enumerable examples."""
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import runpy

ROOT = Path(__file__).resolve().parent
checks = runpy.run_path(str(ROOT / "check.py"))


def sums(prefix, h):
    return [sum(row) for row in combinations_with_replacement(prefix, h)]


def valid(prefix, h):
    values = sums(prefix, h)
    return len(set(values)) == len(values)


def first_gap(prefix, h):
    values = sums(prefix, h - 1)
    differences = {a-b for a in values for b in values if a>b}
    return next(x for x in range(1, len(differences)+2) if x not in differences)


def replay(program, h, prefix, g):
    inp = " ".join(map(str, [h, len(prefix)-1, g, *prefix[1:]]))+"\n"
    result = subprocess.run([str(program)], input=inp, text=True, capture_output=True)
    assert result.returncode in (0, 1), (result.returncode, result.stderr)
    return result.returncode == 0


def test():
    count = 0
    with TemporaryDirectory() as folder:
        folder = Path(folder)
        source = (ROOT / "cover.cpp").read_text()
        assert source.count("Solver sol(h,60);") == 1
        # Keep only weights through 1 stored in full to exercise signed
        # recursion on instances where the ordinary code would use bitsets.
        (folder / "recursive.cpp").write_text(
            source.replace("Solver sol(h,60);", "Solver sol(h,1);"))
        for cpp in [ROOT / "cover.cpp", folder / "recursive.cpp"]:
            program = folder / "check"
            subprocess.run(["c++", "-std=c++20", "-O2", "-I", str(ROOT),
                            str(cpp), "-o", str(program)], check=True)
            for h in range(3, 9):
                w = [0, 1]
                for _ in range(3):
                    x = w[-1]+1
                    while not valid(w+[x], h):
                        try:
                            checks["unique"](h, w+[x])
                        except AssertionError:
                            pass
                        else:
                            raise AssertionError(("invalid prefix passed", h, w, x))
                        x += 1
                    checks["unique"](h, w+[x])
                    # An overshoot skips at least one admissible choice.
                    assert not replay(program, h, w+[x+1], 1)
                    w.append(x)
                    g = first_gap(w, h)
                    assert replay(program, h, w, g)
                    assert not replay(program, h, w, g+1)
                    count += 1
    print(f"Passed {count} tiny comparisons, including raised gap and skipped-choice tests.")


if __name__ == "__main__":
    test()
