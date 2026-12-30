"""Offline integrity checks for the reviewed catalog and evidence files."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def verify_lean_sources(submissions):
    records = json.loads((ROOT/"data/records.json").read_text())
    records.extend(json.loads((ROOT/"data/open-submissions.json").read_text()))
    for row in json.loads((ROOT/"data/open-submissions.json").read_text()):
        require(any(re.fullmatch(r"https://github[.]com/(?:sarveshkapre/discoveries|crypto-conjura/crypto-conjura[.]github[.]io)/pull/[0-9]+", item["url"]) for item in row["links"]), "Missing public PR evidence for " + row["id"])
    expected = {}
    for row in records:
        for item in row["links"]:
            if urlsplit(item["url"]).path.endswith(".lean"):
                expected.setdefault(item["url"], set()).add(row["id"])
    manifest = json.loads((ROOT/"evidence/lean/manifest.json").read_text())
    require(manifest["schema_version"] == 1, "Unsupported Lean source manifest")
    ids = [row["id"] for row in records]
    require(len(set(ids)) == len(ids), "Duplicate contribution ID")
    for row in records:
        for ref in row["links"]:
            url = urlsplit(ref["url"])
            if url.netloc != "github.com":
                continue
            prefix = re.match(r"^/sarveshkapre/discoveries/(blob|tree)/main/(.*)$", url.path)
            if prefix:
                target = (ROOT/unquote(prefix[2])).resolve()
                require(target.is_relative_to(ROOT) and (target.is_file() if prefix[1] == "blob" else target.exists()), f"Broken archive link for {row['id']}")
    seen = set()
    mirrored = set()

    def check_blob(path, blob):
        target = ROOT/path
        require(target.is_file() and not target.is_symlink() and target.resolve().is_relative_to(ROOT), f"Invalid archived path: {path}")
        require(git_blob(target) == blob, f"Lean source or notice differs from upstream: {path}")
        mirrored.add(target)

    for item in manifest["sources"]:
        url = item["source_url"]
        require(url not in seen and url in expected, f"Unexpected Lean source: {url}")
        seen.add(url)
        require(set(item["claims"]) == expected[url], f"Claim mismatch for {url}")
        if item["status"] == "archived":
            check_blob(item["local_path"], item["blob"])
        else:
            require(item["status"] == "linked" and item.get("reason"), f"Missing coverage note for {url}")
        for notice in item.get("notices", []):
            if notice.get("local_path"):
                check_blob(notice["local_path"], notice["blob"])

    require(set(expected) == seen, "A catalog Lean source is missing from the index")
    direct_by_url = {item["source_url"]: item for item in manifest["sources"]}
    pr_manifest = json.loads((ROOT/"evidence/submissions/manifest.json").read_text())
    require(pr_manifest["schema_version"] == 1, "Unsupported PR source manifest")
    expected_prs = {(repo, pr["number"]): pr["state"] for repo, prs in submissions.items() for pr in prs if pr["state"] != "merged"}
    actual_prs = {}
    for pr in pr_manifest["submissions"]:
        key = (pr["repository"], pr["number"])
        require(key not in actual_prs and re.fullmatch(r"[0-9a-f]{40}", pr["commit"]), f"Unexpected PR revision: {key}")
        require(re.fullmatch(r"[0-9a-f]{40}", pr["base_commit"]), f"Unpinned PR base: {key}")
        actual_prs[key] = pr["state"]
        paths = [file["upstream_path"] for file in pr["files"]]
        require(len(paths) == len(set(paths)), f"Duplicate PR file: {key}")
        require(pr["pr_url"] == f"https://github.com/{key[0]}/pull/{key[1]}", f"Incorrect PR URL: {key}")
        expected_claims = {r["id"] for r in records if f"{key[0]}#{key[1]}" in r["prs"]}
        require(set(pr["claims"]) == expected_claims, f"Incorrect PR claim mapping: {key}")
        for file in pr["files"]:
            require(file["upstream_path"].endswith(".lean") and re.fullmatch(r"[0-9a-f]{40}", file["blob"]), f"Invalid Lean file in {key}")
            require(file["source_url"].startswith("https://github.com/") and ("/blob/" + pr["commit"] + "/") in file["source_url"], f"Unpinned file URL in {key}")
            if file["status"] == "archived":
                check_blob(file["local_path"], file["blob"])
            elif file["status"] == "catalog":
                catalog_url = file.get("catalog_source_url", file["source_url"])
                source = direct_by_url.get(catalog_url)
                require(source and source.get("blob") == file["blob"], f"Catalog reference has a different blob: {key}")
            else:
                require(file["status"] == "linked" and file.get("reason"), f"Missing PR file status: {key}")
            for notice in file.get("notices", []):
                if notice.get("local_path"):
                    check_blob(notice["local_path"], notice["blob"])
    # An open paper-only submission is supported by a public pinned PDF, outside the Lean archive.
    # No archived revision may be reclassified through this path.
    for repo, entries in submissions.items():
        for pr in entries:
            if "paper" not in pr:
                continue
            key = repo, pr["number"]
            require(key not in actual_prs and pr["state"] == "open", f"Unexpected paper submission: {key}")
            require(repo == "crypto-conjura/crypto-conjura.github.io", f"Unexpected paper repo: {key}")
            matches = [r for r in records if f"{repo}#{key[1]}" in r["prs"]]
            require(len(matches) == 1, f"Missing or ambiguous paper record: {key}")
            record = matches[0]
            urls = {u["url"] for u in record["links"]}
            require(pr["paper"] in urls and f"https://github.com/{repo}/pull/{key[1]}" in urls, f"Unlinked paper: {key}")
            pinned = re.fullmatch(r"https://github[.]com/sarveshkapre/crypto-conjura[.]github[.]io/blob/[a-f0-9]{40}/c/([0-9]{4})/pdf/proof[.]pdf", pr["paper"])
            require(pinned and record["id"] == "crypto-" + pinned[1], f"Unpinned or mismatched proof: {key}")
            require(record["status"] == "Under review" and not any(urlsplit(u).path.endswith(".lean") for u in urls), f"Check paper-only status: {key}")
            actual_prs[key] = pr["state"]
    require(actual_prs == expected_prs, "PR source index differs from unmerged submission records")
    for directory in [ROOT/"evidence/lean", ROOT/"evidence/submissions"]:
        files = {p for p in directory.rglob("*") if p.is_file() and p != directory/"manifest.json"}
        checked = {p for p in mirrored if p.is_relative_to(directory)}
        require(files == checked, f"Unlisted or missing file in {directory.name}")
    return len(seen)


def verify_pending_papers():
    index = (ROOT/"ALPHAXIV.md").read_text()
    report = (ROOT/"research-report.html").read_text()
    editions = json.loads((ROOT/"data/alphaxiv.json").read_text())
    for source in (ROOT/"solves").glob("*/source.json"):
        if not json.loads(source.read_text()).get("site_pending"):
            continue
        slug = source.parent.name
        pending = f"https://sarveshkapre.com/papers/{slug}/"
        archive = f"https://github.com/sarveshkapre/discoveries/tree/main/solves/{slug}/"
        require(pending not in index and pending not in report, f"Premature site link for {slug}")
        if slug in editions:
            pair = f']({editions[slug]["url"]}) · [Paper and proofs]({archive})'
            require(pair in index, f"Missing public proof link for {slug}")


def verify():
    subprocess.run([sys.executable, "-I", "-B", str(ROOT/"scripts/catalog.py")], check=True)
    subprocess.run([sys.executable, "-I", "-B", str(ROOT/"scripts/portfolio.py")], check=True)
    verify_pending_papers()
    archive = json.loads((ROOT/"data/community-files.json").read_text())
    submissions = json.loads((ROOT/"data/submissions.json").read_text())
    lean_sources = verify_lean_sources(submissions)
    merged = {f"{repo}#{r['number']}" for repo, rows in submissions.items() for r in rows if r["state"] == "merged"}
    require(archive.keys() == merged, "Merged-PR manifest differs from submission data")
    for key, record in archive.items():
        directory = ROOT/record["directory"]
        require(key == f"{record['repository']}#{record['number']}", f"Source mismatch for {key}")
        require(re.fullmatch(r"[0-9a-f]{40}",record["commit"]), f"Unpinned source for {key}")
        names = [artifact["name"] for artifact in record["files"]]
        require(len(names) == len(set(names)), f"Duplicate local Lean file path for {key}")
        for artifact in record["files"]:
            path = directory/artifact["name"]
            require(path.resolve().is_relative_to(directory.resolve()), f"Invalid archive path for {key}")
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
    bundle = ROOT/'collaborations/three-proofs-2026'
    published = (bundle/'SHA256SUMS').read_text().splitlines()
    files = {p.relative_to(bundle).as_posix() for p in bundle.rglob('*')
             if p.is_file() and p.name != 'SHA256SUMS' and '.lake' not in p.parts
             and '__pycache__' not in p.parts}
    for entry in published:
        checksum, name = entry.split('  ',1)
        require(name in files and not (bundle/name).is_symlink(), 'Check bundle path '+name)
        require(hashlib.sha256((bundle/name).read_bytes()).hexdigest() == checksum,
                'Check bundled paper or proof '+name)
        files.remove(name)
    require(not files, 'Unlisted bundle artifacts: '+str(files))
    docs = [ROOT/"README.md", ROOT/"PRIORITY.md", ROOT/"CONTRIBUTING.md", ROOT/"community/README.md", *(ROOT/"catalog").rglob("*.md"), *(ROOT/"solves").glob("*/README.md"), *(ROOT/"solves").glob("*/verification.md")]
    docs.extend([ROOT/"collaborations/README.md", ROOT/"collaborations/manuscripts.md"])
    docs.extend(bundle.glob('*.md'))
    for doc in docs:
        text = doc.read_text()
        targets = [m[1] or m[2] for m in re.finditer(r"\]\((?:<([^>]+)>|([^\s)]+))\)",text)]
        targets.extend(re.findall(r'(?:href|src)="([^"]+)"',text))
        for target in targets:
            if target.startswith(("https://","#")):
                continue
            path = (doc.parent/unquote(target.split("#")[0])).resolve()
            require(path.is_relative_to(ROOT) and path.exists(),f"Unresolved link in {doc.name}: {target}")
    print(f"Verified {len(archive)} merged submissions, {lean_sources} indexed Lean sources, {len(paths)} package and community files and local links in {len(docs)} documents.")


if __name__ == "__main__":
    verify()
