#!/usr/bin/env python3
"""Build a clean, offline copy and replay each module using Lean's kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]+)\]")


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def verify(meta):
    paths = set()
    expected = set()
    for entry in meta["modules"]:
        name = entry["name"]
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", name), "Invalid module")
        path = ROOT / (name + ".lean")
        require(path not in paths and not path.is_symlink(), path.name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == entry["sha256"], path.name)
        require(not expected.intersection(entry["declarations"]), "Duplicate declaration")
        expected.update(entry["declarations"])
        paths.add(path)
    require(paths == set(ROOT.glob("*.lean")), "Unexpected Lean files")
    print(f"Source integrity passed for {len(paths)} modules and {len(expected)} named declarations.")


def second_kernel(meta, tc, cwd, env, prefix):
    """Stream the dependency closure of every named root to Nanoda."""
    targets = [d for entry in meta["modules"] for d in entry["declarations"]]
    require(all(re.fullmatch(r"[A-Za-z0-9_.]+", x) for x in targets), "Invalid export name")
    allow = json.loads((ROOT / "nanoda.json").read_text())
    require(set(allow["permitted_axioms"]) == ALLOWED and
            allow["unpermitted_axiom_hard_error"] is True and
            allow["use_stdin"] is True, "Unexpected Nanoda input")
    (cwd / "nanoda.json").write_text(json.dumps(allow))
    exporter = str(tc / "bin/leanexport")
    checker = str(tc / "bin/nanoda_bin")
    print(f"Exporting the dependencies of {len(targets)} named roots to Nanoda.", flush=True)
    for f in [exporter, checker]:
        print(Path(f).name, hashlib.sha256(Path(f).read_bytes()).hexdigest())
    with tempfile.TemporaryFile() as errors:
        with subprocess.Popen(prefix + [exporter, "Readout", "--", *targets],
                              env=env, cwd=cwd, stdout=subprocess.PIPE, stderr=errors) as exp:
            result = subprocess.run(prefix + [checker, "nanoda.json"], env=env, cwd=cwd,
                                    stdin=exp.stdout, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            exp.stdout.close()
            code = exp.wait()
        errors.seek(0)
        err = errors.read().decode(errors="replace")
        require(code == 0 and not err.strip(), err or f"leanexport failed with {code}")
    print(result.stdout.strip())
    ok = re.search(r"Checked (\d+) declarations with no errors", result.stdout)
    require(result.returncode == 0 and ok and int(ok[1]) >= len(targets), "Nanoda failed")
    require(set(re.findall(r"^axiom (\w+(?:\.\w+)?)", result.stdout, re.M)) == ALLOWED,
            "Unexpected axiom output")


def replay(meta, tc, lib, isolated, nanoda):
    tc, lib = tc.resolve(), lib.resolve()
    require(isolated or sys.platform == "darwin", "Use a separate isolated offline host.")
    imports = [lib / ".lake/build/lib/lean"]
    imports += sorted((lib / ".lake/packages").glob("*/.lake/build/lib/lean"))
    require(imports[0].is_dir() and len(imports) > 1, "Missing prebuilt Mathlib or dependencies")
    require(all((tc / "bin" / name).is_file() for name in ("lean", "leanchecker")), "Toolchain")
    with tempfile.TemporaryDirectory(prefix="square-privacy-") as tmp:
        cwd = Path(tmp).resolve()
        env = {"HOME": str(cwd), "TMPDIR": str(cwd), "LANG": "en_US.UTF-8",
               "PATH": f"{tc / 'bin'}:/usr/bin:/bin", "LEAN_SYSROOT": str(tc),
               "LEAN_NUM_THREADS": "3", "LEAN_PATH": os.pathsep.join(["."] + list(map(str, imports)))}
        prefix = [] if isolated else [
            "/usr/bin/sandbox-exec", "-D", "TOOLCHAIN=" + str(tc), "-D", "SOURCE=" + str(lib),
            "-D", "OUTPUT=" + str(cwd), "-f", str(ROOT / "deny-network.sb")]

        def run(exe, *args):
            cp = subprocess.run(prefix + [str(tc / "bin" / exe), *args], cwd=cwd, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            require(cp.returncode == 0, cp.stdout or f"Exit status {cp.returncode}")
            return cp.stdout.strip()

        version = run("lean", "--version")
        require(f"version {meta['lean']}," in version, version)
        print(version)
        print("Expected Mathlib revision supplied by the caller", meta["mathlib"])
        print("External offline isolation" if isolated else "Local macOS sandbox with network disabled")
        for entry in meta["modules"]:
            name = entry["name"]
            file = name + ".lean"
            print("Compiling", name, flush=True)
            shutil.copyfile(ROOT / file, cwd / file)
            require(hashlib.sha256((cwd / file).read_bytes()).hexdigest() == entry["sha256"], file)
            log = run("lean", "-j3", "-o", name + ".olean", file)
            printed = []
            for line in log.splitlines():
                match = REPORT.fullmatch(line)
                require(match and set(match[2].split(", ")) <= ALLOWED, line)
                printed.append(match[1])
                print(line)
            require(sorted(printed) == sorted(entry["declarations"]), "Axiom report mismatch for " + name)
        for entry in meta["modules"]:
            name = entry["name"]
            log = run("leanchecker", "-v", name)
            require("replaying " + name in log.splitlines(), log)
            print(log, flush=True)
        # A separate caller checks the advertised signatures and a nine-symbol example.
        reports = ROOT.parent / "verification"
        shutil.copyfile(reports / "Inspect.lean", cwd / "Inspect.lean")
        require(hashlib.sha256((cwd / "Inspect.lean").read_bytes()).hexdigest() ==
                "8f74f96bbad6747b34ead80cb05f4d69d71d6b42a38530b5dc9fb913a3f02534", "Unexpected signature check")
        printed = run("lean", "-j3", "Inspect.lean")
        require(printed == (reports / "Inspect.txt").read_text().strip(),
                "The printed Lean statements differ from verification/Inspect.txt")
        print("Printed signatures and the nine-symbol example checked.", flush=True)
        if nanoda:
            second_kernel(meta, tc, cwd, env, prefix)
        print("PASS. All modules compiled and replayed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integrity-only", action="store_true", help="check source hashes only")
    parser.add_argument("--toolchain", type=Path, help="directory with bin/lean and bin/leanchecker")
    parser.add_argument("--mathlib", type=Path, help="prebuilt offline Mathlib root")
    parser.add_argument("--isolated-host", action="store_true",
                        help="use only inside an already isolated, credential-free, offline host")
    parser.add_argument("--nanoda", action="store_true",
                        help="add an independent check with the matching leanexport and nanoda_bin")
    opts = parser.parse_args()
    meta = json.loads((ROOT / "manifest.json").read_text())
    verify(meta)
    if opts.integrity_only:
        return
    require(opts.toolchain and opts.mathlib, "Provide --toolchain and --mathlib for a full replay.")
    replay(meta, opts.toolchain, opts.mathlib, opts.isolated_host, opts.nanoda)


if __name__ == "__main__":
    main()
