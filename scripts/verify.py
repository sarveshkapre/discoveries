"""Offline integrity checks for the reviewed catalog and evidence files."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def verify():
    subprocess.run([sys.executable, "-I", "-B", str(ROOT/"scripts/catalog.py")], check=True)
    archive = json.loads((ROOT/"data/community-files.json").read_text())
    submissions = json.loads((ROOT/"data/submissions.json").read_text())
    merged = {f"{repo}#{r['number']}" for repo, rows in submissions.items() for r in rows if r["state"] == "merged"}
    require(archive.keys() == merged, "Merged-PR manifest differs from submission data")
    for key, record in archive.items():
        directory = ROOT/record["directory"]
        require(key == f"{record['repository']}#{record['number']}", f"Source mismatch for {key}")
        require(re.fullmatch(r"[0-9a-f]{40}",record["commit"]), f"Unpinned source for {key}")
        for artifact in record["files"]:
            path = directory/artifact["name"]
            require(path.name == Path(artifact["path"]).name and git_blob(path)==artifact["blob"], f"Git blob mismatch for {key}")
        for name in ("license","notice"):
            if name in record:
                oid = record[name]
                require(git_blob(directory.parent/"notices"/(oid+"-"+name.upper())) == oid, f"Notice mismatch for {key}")
    manifest = {}
    for line in (ROOT/"data/artifacts.sha256").read_text().splitlines():
        checksum, filename = line.split("  ",1)
        require(filename not in manifest, f"Duplicate checksum for {filename}")
        manifest[filename] = checksum
    paths = {p.relative_to(ROOT).as_posix() for group in ("community","solves") for p in (ROOT/group).rglob("*") if p.is_file() and ".lake" not in p.parts and "__pycache__" not in p.parts and p.suffix not in (".olean",".ilean")}
    require(paths == manifest.keys(), "Evidence file inventory differs from checksum manifest")
    for name, checksum in manifest.items():
        path = ROOT/name
        require(not path.is_symlink() and path.resolve().is_relative_to(ROOT), "Non-local artifact: "+name)
        require(hashlib.sha256(path.read_bytes()).hexdigest()==checksum,"SHA-256 mismatch: "+name)
    docs = [ROOT/"README.md", ROOT/"CONTRIBUTING.md", ROOT/"community/README.md", *(ROOT/"catalog").rglob("*.md"), *(ROOT/"solves").glob("*/README.md"), *(ROOT/"solves").glob("*/verification.md")]
    for doc in docs:
        text = doc.read_text()
        targets = [m[1] or m[2] for m in re.finditer(r"\]\((?:<([^>]+)>|([^\s)]+))\)",text)]
        targets.extend(re.findall(r'(?:href|src)="([^"]+)"',text))
        for target in targets:
            if target.startswith(("https://","#")):
                continue
            path = (doc.parent/unquote(target.split("#")[0])).resolve()
            require(path.is_relative_to(ROOT) and path.exists(),f"Unresolved link in {doc.name}: {target}")
    print(f"Verified {len(archive)} merged submissions, {len(paths)} evidence files and local links in {len(docs)} documents.")


if __name__ == "__main__":
    verify()
