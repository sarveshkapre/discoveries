"""Offline source rebuild and kernel replay of the original proof and both referee checks."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def unpack(root):
    manifest = (HERE / "SHA256SUMS").read_bytes()
    assert hashlib.sha256(manifest).hexdigest() == "17c076f332c630f6f653213ed145e69f6b100e225f091331c4c6c67c7427b72c"
    entries = dict((n, h) for h, n in (line.split("  ", 1) for line in manifest.decode().splitlines()))
    source_dir = HERE / "src"
    assert len(entries) == 64
    assert set(entries) == {f.relative_to(source_dir).as_posix() for f in source_dir.rglob("*.lean")}
    sources = {}
    for name, expected in entries.items():
        rel = Path(name)
        assert not rel.is_absolute() and ".." not in rel.parts and rel.suffix == ".lean"
        data = (source_dir / rel).read_bytes()
        assert hashlib.sha256(data).hexdigest() == expected, name
        file = root / rel
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)
        sources[".".join(rel.with_suffix("").parts)] = file
    print("Verified 64 source hashes. Rebuilding 64 Lean modules.", flush=True)
    return sources


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", required=True, type=Path)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=2, choices=(1, 2, 3, 4))
    return parser.parse_args()


def main():
    args = arguments()
    toolchain = args.toolchain.resolve()
    mathlib = args.mathlib.resolve()
    version = subprocess.check_output([toolchain/"bin/lean", "--version"], text=True).strip()
    if not re.search(r"version 4\.33\.1\b", version):
        raise ValueError(version)
    print(version, flush=True)
    def revision(path):
        return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    assert revision(mathlib) == MATHLIB
    libs = [mathlib/".lake/build/lib/lean"]
    print(f"Mathlib {MATHLIB}", flush=True)
    for dep in json.loads((mathlib/"lake-manifest.json").read_text())["packages"]:
        lib = mathlib/".lake/packages"/dep["name"]
        assert revision(lib) == dep["rev"], dep["name"]
        if (lib/".lake/build/lib/lean").is_dir():
            libs.append(lib/".lake/build/lib/lean")

    with tempfile.TemporaryDirectory(dir="/private/tmp" if sys.platform == "darwin" else None) as tmp:
        root = Path(tmp).resolve()
        source, build = root/"src", root/"build"
        build.mkdir()
        files = unpack(source)
        env = {"PATH":f"{toolchain}/bin:/usr/bin:/bin", "LEAN_PATH":os.pathsep.join(map(str,[build,*libs])),
               "TMPDIR":str(root), "LEAN_NUM_THREADS":"2"}
        wrapper = []
        if sys.platform == "darwin":
            # The compiler can read its own installation, the pinned libraries and scratch.
            allowed = [toolchain, *libs, root]
            home = Path.home()
            parent_rules = ' '.join(f'(literal "{p}")' for f in allowed for p in f.parents if p.is_relative_to(home))
            read_rules = ' '.join(f'(subpath "{p}")' for p in allowed)
            policy = (f'(version 1)(allow default)(deny network*)(deny file-read* (subpath "{home}"))'
                      f'(allow file-read-metadata {parent_rules})(allow file-read* {read_rules})'
                      f'(deny file-write*)(allow file-write* (subpath "{root}"))')
            wrapper = ["/usr/bin/sandbox-exec", "-p", policy]
        def run(program, *flags):
            result = subprocess.run([*wrapper, toolchain/"bin"/program, *flags], env=env, cwd=source,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
                raise RuntimeError(f"{program}: {result.returncode}\n{result.stdout}")
            return result.stdout.rstrip()
        def compile_one(name):
            rel = files[name].relative_to(source)
            out = build / rel.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            output = run("lean", "-j1", "-o", out, rel)
            return f"Compiled {name}\n{output}".rstrip()
        dependencies = {name: set(re.findall(r"^(?:public )?import (\S+)", f.read_text(), re.M)) & files.keys()
                        for name, f in files.items()}
        done = set()
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            while len(done) != len(files):
                ready = sorted(n for n, ds in dependencies.items() if n not in done and ds <= done)
                assert ready, "Local import cycle"
                for out in pool.map(compile_one, ready):
                    print(out, flush=True)
                done.update(ready)
        for name in sorted(files):
            print(run("leanchecker", "-v", name), flush=True)
        print(f"Rebuilt and kernel-replayed all {len(files)} local modules, including ConnectedCounterexample and RefereeDual.", flush=True)


if __name__ == "__main__":
    main()
