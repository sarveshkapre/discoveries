"""Check the primitive-root submission chain and its archived verdicts offline."""
import hashlib
import json
from pathlib import Path
import sys


def check(ok, context):
    if not ok:
        raise ValueError(context)


def blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def main(root):
    project = root / "research/primitive-root-sums"
    manifest = json.loads((project / "verified-records/complete-submission-manifest.json").read_bytes())
    statement = root / "worktrees/formal/OMAStatements/S_oeis_a260947.lean"
    check(blob(statement.read_bytes()) == manifest["upstream_statement_blob"], "Statement mismatch")
    by_file = {item["file"]: item for item in manifest["files"]}
    check(len(by_file) == len(manifest["files"]) == 14, "Expected fourteen unique files")
    for path, item in by_file.items():
        source = (project / "submission" / path).read_bytes()
        receipt = (project / item["checker_receipt"]).read_bytes()
        check(hashlib.sha256(source).hexdigest() == item["sha256"], path)
        check(len(source) == item["bytes"] and blob(source) == item["git_blob"], path)
        check(hashlib.sha256(receipt).hexdigest() == item["receipt_sha256"], path)
        verdict = json.loads(receipt)
        check(verdict["file"] == path and verdict["ok"] and verdict["verdict"] == "accepted", path)
        check(verdict["target"] == item["target"], path)
        seen = set()
        current = path
        while current != manifest["upstream_statement"]:
            check(current in by_file and current not in seen, f"Invalid dependency of {path}")
            seen.add(current)
            current = by_file[current]["prerequisite"]
    check(sum(p.startswith("reductions/") for p in by_file) == 5, "Expected five reductions")
    check(sum(p.startswith("proofs/") for p in by_file) == 9, "Expected nine proofs")
    print("A260947 statement, 14 sources, prerequisites and 14 saved checker receipts match.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check_evidence.py EXTRACTED_DIRECTORY")
    main(Path(sys.argv[1]))
