"""Verify the working collection and optionally reconstruct selected research paths."""
import argparse
import csv
import hashlib
from pathlib import Path, PurePosixPath
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
SNAPSHOT = ROOT.parent / "sunidhiashtekar"


def require(test, message):
    if not test:
        raise ValueError(message)


def checked_path(name):
    path = PurePosixPath(name)
    require(name and name == path.as_posix() and not path.is_absolute()
            and not set(path.parts).intersection({"..", ".", ".git"})
            and "\\" not in name and ":" not in name, f"Unexpected path {name!r}")
    return path


def local_file(directory, name):
    path = directory / checked_path(name)
    require(path.is_file() and path.resolve() == path, f"Missing or linked file {path}")
    return path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify_index():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(name not in seen, f"Duplicate index entry {name}")
        path = local_file(ROOT, name)
        require(digest(path.read_bytes()) == expected, f"Changed file {name}")
        seen.add(name)
    actual = {p.relative_to(ROOT).as_posix() for folder in ("catalog", "sources", "bundles")
              for p in (ROOT / folder).rglob("*") if p.is_file()
              and "__pycache__" not in p.parts}
    require(seen == actual, f"Unexpected inventory {sorted(seen ^ actual)[:5]}")


def read_collection(prefixes):
    paths = set()
    for manifest in sorted((ROOT / "catalog").glob("*.tsv")):
        name = manifest.stem
        require(re.fullmatch(r"[a-z0-9-]+", name), f"Bad collection name {name}")
        bundle = ROOT / "bundles" / (name + ".zip")
        z = ZipFile(bundle) if bundle.exists() else None
        members = set()
        try:
            with manifest.open(encoding="utf-8", newline="") as stream:
                for row in csv.DictReader(stream, delimiter="\t"):
                    path = checked_path(row["path"])
                    require(path not in paths, f"Duplicate research path {path}")
                    paths.add(path)
                    store = row["location"]
                    if store == "zip":
                        members.add(str(path))
                    if prefixes and not any(path.is_relative_to(p) for p in prefixes):
                        continue
                    if store == "zip":
                        require(z is not None, f"Missing {bundle}")
                        data = z.read(str(path))
                    elif store == "source":
                        data = local_file(ROOT / "sources", str(path)).read_bytes()
                    else:
                        require(store.startswith("snapshot/"), f"Bad location {store}")
                        data = local_file(SNAPSHOT, store[len("snapshot/"):]).read_bytes()
                    require(len(data) == int(row["bytes"]) and digest(data) == row["sha256"],
                            f"Content mismatch {path}")
                    if path.suffix == ".lean":
                        blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
                        require(blob == row["git_blob"], f"Git blob mismatch {path}")
                    yield path, data
            if z:
                require(members == set(z.namelist()) and len(members) == len(z.namelist()),
                        f"Unexpected ZIP members in {bundle.name}")
        finally:
            if z:
                z.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extract", type=Path, metavar="NEW_DIRECTORY",
                        help="Create a new directory and write the verified files there.")
    parser.add_argument("--only", action="append", default=[], metavar="PATH",
                        help="Restrict to this path or subtree. Repeat for more than one.")
    parser.add_argument("--list", action="store_true", help="Print matching paths.")
    args = parser.parse_args()
    prefixes = [checked_path(s.rstrip("/")) for s in args.only]
    verify_index()
    if args.extract:
        args.extract.mkdir(parents=True, exist_ok=False)
    matched = set()
    total = lean = 0
    for path, data in read_collection(prefixes):
        total += 1
        lean += path.suffix == ".lean"
        matched.update(p for p in prefixes if path.is_relative_to(p))
        if args.list:
            print(path)
        if args.extract:
            target = args.extract / path
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as dest:
                dest.write(data)
    require(total > 0 and matched == set(prefixes),
            f"Unmatched paths {sorted(map(str, set(prefixes) - matched))}")
    print(f"Verified {total:,} files including {lean:,} Lean sources.")


if __name__ == "__main__":
    main()
