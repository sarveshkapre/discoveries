"""Build and check the human-readable indexes from the reviewed public records."""
import argparse
from collections import Counter, defaultdict
from datetime import date
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import priority

BRANCH_SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")


def read(path):
    return json.loads((ROOT / path).read_text())


def link(label, url):
    label = label.replace("[", "\\[").replace("]", "\\]")
    return f"[{label}](<{url}>)"


def bullet_links(items):
    return " · ".join(link(item["label"], item["url"]) for item in items)


def software_index(snapshot, research_repos):
    projects = snapshot["projects"]
    as_of = date.fromisoformat(snapshot["as_of"])
    author = snapshot["author"]
    if set(projects).intersection(research_repos):
        raise ValueError("Software and research submission histories overlap")
    sections = []
    totals = Counter()
    for repository, project in projects.items():
        if not re.fullmatch(r"[\w.-]+/[\w.-]+", repository):
            raise ValueError(repository)
        seen = set()
        counts = Counter()
        table = ["| Opened | Pull request | Outcome |", "| --- | --- | --- |"]
        for row in project["pull_requests"]:
            number, state = row["number"], row["state"]
            if not isinstance(number, int) or number < 1 or number in seen or state not in {"merged", "open", "closed"}:
                raise ValueError(f"Invalid submission in {repository}")
            seen.add(number)
            opened = date.fromisoformat(row["created"][:10])
            if opened > as_of:
                raise ValueError(f"{repository}#{number} postdates the snapshot")
            base = "https://github.com/" + repository
            outcome = {"merged": "Merged", "closed": "Closed without merge", "open": "Open"}[state]
            if state == "merged":
                merged = date.fromisoformat(row["merged"][:10])
                if not opened <= merged <= as_of or not re.fullmatch(r"[a-f0-9]{40}", row["commit"]):
                    raise ValueError(f"Invalid merge evidence for {repository}#{number}")
                outcome += " " + link(merged.isoformat(), f"{base}/commit/{row['commit']}")
            elif "commit" in row or "merged" in row:
                raise ValueError(f"Unexpected merge evidence for {repository}#{number}")
            pr = link(f"#{number} {row['title']}".replace("|", "\\|"), f"{base}/pull/{number}")
            table.append(f"| {opened} | {pr} | {outcome} |")
            counts[state] += 1
        totals.update(counts)
        sections.extend(["## " + repository, project["summary"], "\n".join(table)])
    intro = (f"The public record through {as_of} includes {sum(totals.values())} pull requests by "
             f"{author} in these {len(projects)} repositories. {totals['merged']} merged, "
             f"{totals['closed']} closed without merge and {totals['open']} remained open. "
             "Each merged row links the recorded merge commit.")
    return "\n\n".join(["# Software contribution history", intro,
                         "The [research catalog](README.md) counts scientific claims. The "
                         "[research-community submission history](submissions.md) covers Left to Solve, "
                         "Crypto Conjura and P=NP OpenGOAT. This register covers QARK and software in "
                         f"{author}’s repositories through discoveries PR #2. [Source data](../data/software-submissions.json)",
                         *sections])


def lean_index(records, sources, packages):
    proof_packages = [p for p in packages if any((ROOT / "solves" / p["slug"]).rglob("*.lean"))]
    by_url = {item["source_url"]: item for item in sources}
    mirrored = sum(item["status"] == "archived" for item in sources)
    lines = ["# Lean source index",
             f"The public catalog cites {len(sources)} Lean source URLs. {mirrored} have byte-matched copies in this archive. The remaining {len(sources) - mirrored} link upstream with the reason recorded in the manifest.",
             "The [featured packages](../solves/) contain pinned projects and replay instructions. The [community archive](../community/) preserves sources from merged submissions. This index also covers Lean artifacts cited by preliminary findings, formalizations and closed attempts.",
             " · ".join(link(p["title"], "../solves/" + p["slug"] + "/") for p in proof_packages),
             link("Source manifest and provenance", "../evidence/lean/manifest.json") + " · " + link("Lean in unmerged submissions", "unmerged-lean.md")]
    groups = defaultdict(list)
    for row in records:
        artifacts = [item for item in row["links"] if item["url"] in by_url]
        if artifacts:
            groups[row["domain"]].append((row, artifacts))
    for domain, entries in sorted(groups.items()):
        lines.append("## " + domain)
        table = ["| Contribution | Review status | Lean source |", "| --- | --- | --- |"]
        for row, artifacts in sorted(entries, key=lambda entry: entry[0]["title"].casefold()):
            links = []
            for artifact in artifacts:
                source = by_url[artifact["url"]]
                if source["status"] == "archived":
                    local = link(artifact["label"], "../" + source["local_path"])
                    upstream = link("upstream", source["source_url"])
                    links.append(f"{local} ({upstream})")
                else:
                    links.append(link(artifact["label"] + " (upstream)", source["source_url"]))
            title = link(row["title"], "records/" + row["id"] + ".md")
            table.append("| " + " | ".join([title, row["status"], " · ".join(links)]).replace("\n", " ") + " |")
        lines.append("\n".join(table))
    return "\n\n".join(lines)


def unmerged_index(submissions, lean_sources, records):
    by_url = {item["source_url"]: item for item in lean_sources}
    by_blob = {item["blob"]: item for item in lean_sources if item.get("blob") and item.get("local_path")}
    titles = {row["id"]: row["title"] for row in records}
    nfiles = sum(len(pr["files"]) for pr in submissions)
    lines = ["# Lean in unmerged submissions",
             f"{nfiles} changed Lean file entries across {len(submissions)} open or closed-unmerged pull requests. Review status refers to the PR. Copies and upstream links point to individual source files.",
             "Changed Lean files at the recorded pull-request heads. Each link identifies the source revision that was inspected. A proposal can have other evidence, such as a manuscript, even when its diff contains no Lean file."]
    for state, heading in [("open", "Open submissions"), ("closed", "Closed without merge")]:
        rows = [item for item in submissions if item["state"] == state]
        lines.append(f"## {heading}")
        table = ["| Pull request | Contribution | Changed Lean files |", "| --- | --- | --- |"]
        for row in sorted(rows, key=lambda item: (item["repository"], -item["number"])):
            sources = []
            for file in row["files"]:
                url = file["source_url"]
                label = Path(file["upstream_path"]).name
                existing = by_url.get(file.get("catalog_source_url", url)) or by_blob.get(file.get("blob")) or {}
                local_path = file.get("local_path") or existing.get("local_path")
                if local_path:
                    sources.append(link(label, "../" + local_path) + " (" + link("upstream", url) + ")")
                else:
                    sources.append(link(label + " (upstream)", url))
            pr = link(row["repository"].split("/")[1] + " #" + str(row["number"]), row["pr_url"])
            claims = " · ".join(link(titles[key], "records/" + key + ".md") for key in row["claims"])
            files = " · ".join(sources) or ("Unconfirmed" if row.get("coverage_note") else "None")
            for note in ("scope_note", "coverage_note"):
                if row.get(note):
                    files += " · " + row[note]
            table.append(f"| {pr} | {claims} | {files} |")
        lines.append("\n".join(table))
    return "\n\n".join(lines)


def render():
    records = read("data/records.json") + read("data/open-submissions.json")
    submissions = read("data/submissions.json")
    archive = read("data/community-files.json")
    packages = [read(p) for p in sorted((ROOT / "solves").glob("*/source.json"))]
    review = priority.load_review(records)
    reviews = priority.by_record(review)
    by_id = {x["id"]: x for x in records}
    if len(by_id) != len(records):
        raise ValueError("Duplicate contribution ID")
    # Two claims in the same paper can share a DOI. Match the claim title as well.
    publication_titles = {}
    reserved_ids = set(by_id)
    for row in records:
        title = " ".join(row["title"].casefold().split())
        for item in row["links"]:
            url = urlsplit(item["url"])
            if url.hostname not in {"doi.org", "dx.doi.org"}:
                continue
            key = (title, url.path.rstrip("/").casefold())
            previous = publication_titles.setdefault(key, row["id"])
            if previous != row["id"]:
                raise ValueError(f"Same title and DOI in {previous} and {row['id']}")
        for alias in row.get("aliases", []):
            if not BRANCH_SLUG.fullmatch(alias) or alias in reserved_ids:
                raise ValueError(f"Invalid or duplicate former record ID: {alias}")
            reserved_ids.add(alias)
    packages_by_record = defaultdict(list)
    outputs = {}
    for p in packages:
        if not BRANCH_SLUG.fullmatch(p["slug"]) or not p["records"]:
            raise ValueError(p["slug"])
        if p.get("registry"):
            comparator = read(f"solves/{p['slug']}/proof/comparator.json")
            if set(comparator["theorem_names"]) != set(p["registry"]["statements"]):
                raise ValueError(f"Registry and comparator disagree in {p['slug']}")
            paper = ROOT / "solves" / p["slug"] / "paper.pdf"
            if hashlib.sha256(paper.read_bytes()).hexdigest() != p["paper"]["sha256"]:
                raise ValueError(f"Paper edition mismatch in {p['slug']}")
        for rid in p["records"]:
            if rid not in by_id:
                raise ValueError(rid)
            packages_by_record[rid].append(p)
    prmap = {f"{repo}#{pr['number']}": (repo, pr) for repo, prs in submissions.items() for pr in prs}
    if len(prmap) != sum(map(len, submissions.values())):
        raise ValueError("Duplicate submission")
    by_pr = defaultdict(list)
    for row in records:
        rid = row["id"]
        if not BRANCH_SLUG.fullmatch(rid) or not all(row[k] for k in ("title","result","problem","field","kind","status","links")):
            raise ValueError(rid)
        date.fromisoformat(row["date"])
        follow = row.get("followUp")
        if follow is not None:
            if not follow["text"].strip() or not follow["links"] or any(not x["label"].strip() for x in follow["links"]):
                raise ValueError(f"Incomplete community evidence for {rid}")
        for item in row["links"] + (follow["links"] if follow else []):
            url = urlsplit(item["url"])
            if url.scheme != "https" or not url.hostname or url.username or url.password:
                raise ValueError(f"Invalid public link in {rid}")
        for ref in row["prs"]:
            if ref not in prmap:
                raise ValueError(ref)
            by_pr[ref].append(row)
        parts = [f"# {row['title']}", f"{row['field']} · {row['date']} · {row['kind']}",
                 f"**Question.** {row['problem']}", f"**Result.** {row['result']}",
                 f"**Verification.** {row['status']}." + (" " + row["reviewNote"] if row.get("reviewNote") else "")]
        if comparison := reviews.get(rid):
            verdict = priority.label_for(review, comparison, rid)
            parts.append(f"**{verdict}.** {comparison['comparison']} " +
                         link("Literature review", "../../PRIORITY.md#" + comparison["problem"]) +
                         " · " + bullet_links(comparison["links"]))
        if follow:
            parts.append(f"**Community update.** {follow['text']} " + bullet_links(follow["links"]))
        if row.get("outcome"):
            parts.append(f"**Recorded outcome.** {row['outcome']}.")
        if row.get("method"):
            parts.append(f"**Method and credit.** {row['method']}")
        else:
            parts.append("**AI assistance.** The catalog has no result-specific disclosure.")
        if packages_by_record[rid]:
            parts.append("**In this archive.** " + " · ".join(link(p["title"], f"../../solves/{p['slug']}/") for p in packages_by_record[rid]))
        for ref in row["prs"]:
            if ref in archive and archive[ref]["files"]:
                parts.append(link("Archived Lean files for "+ref, "../../"+archive[ref]["directory"]+"/"))
        parts += ["## Sources", "\n".join("- "+link(item["label"],item["url"]) for item in row["links"])]
        outputs[f"catalog/records/{rid}.md"] = "\n\n".join(parts)
        for alias in row.get("aliases", []):
            canonical = link("Current record, evidence and attribution", rid + ".md")
            outputs[f"catalog/records/{alias}.md"] = f"# {row['title']}\n\n{canonical}."

    if by_pr.keys() != prmap.keys():
        raise ValueError("A community submission has no linked record")
    domains = defaultdict(list)
    for row in sorted(records,key=lambda x:(x["date"], x["id"]), reverse=True):
        domains[row["domain"]].append(row)
    for domain, group in domains.items():
        parts = [f"# {domain}", f"{len(group)} public records. Each title opens the statement, evidence and review history."]
        for kind in sorted({x["kind"] for x in group}):
            subset = [x for x in group if x["kind"]==kind]
            parts += [f"## {kind}", "\n".join("- " + link(x["title"],f"records/{x['id']}.md") + f" · {x['status']} · {x['date']}" for x in subset)]
        outputs[f"catalog/{domain.lower()}.md"] = "\n\n".join(parts)
    index = ["# Contribution catalog", f"{len(records)} deduplicated records from the public research portfolio. One problem can have several submissions and several distinct results. A status applies to the claim described in its record. Entries with source references alone describe author-reported checks. A formal proof, an experiment and independent review are distinct forms of evidence.",
        " · ".join(link(f"{domain} ({len(domains[domain])})",domain.lower()+".md") for domain in sorted(domains)),
        link("Literature review","../PRIORITY.md")+" · "+link("Lean source index","lean.md")+" · "+link("Chronological index","timeline.md")+" · "+link("Community submissions","submissions.md")+" · "+link("Software contribution history","software-history.md")+" · "+link("Core records","../data/records.json")+" · "+link("Open PR records","../data/open-submissions.json"),
        "| Contribution type | Records |\n| --- | ---: |\n"+"\n".join(f"| {k} | {n} |" for k,n in Counter(x["kind"] for x in records).most_common()),
        "Source and attribution details appear on each record. A proof merged by a community project can still be awaiting comparison with the original conjecture. A registration verifies the named formal statement. Journal review and historical priority require separate evidence."]
    outputs["catalog/README.md"] = "\n\n".join(index)
    timeline=["# Research timeline","Dates follow the public contribution records. Pull-request opening and merge dates are available in the [submission index](submissions.md)."]
    for d in sorted({x["date"] for x in records},reverse=True):
        timeline.extend([f"## {d}","\n".join("- "+link(x["title"],f"records/{x['id']}.md")+" · "+x["status"] for x in records if x["date"]==d)])
    outputs["catalog/timeline.md"]="\n\n".join(timeline)
    lines=["# Community submissions", f"{len(prmap)} distinct pull requests. A merged statement, partial proof or correction retains its role in the linked contribution record."]
    for repo, prs in submissions.items():
        counts=Counter(x["state"] for x in prs)
        lines += [f"## {repo}",f"{counts['merged']} merged · {counts['open']} open · {counts['closed']} closed without merge"]
        table=["| Submission | Status | Contribution records |","| --- | --- | --- |"]
        for pr in sorted(prs,key=lambda p:p["number"],reverse=True):
            n=pr["number"]; key=f"{repo}#{n}"
            links=[link(x["title"],f"records/{x['id']}.md") for x in by_pr[key]]
            if key in archive and archive[key]["files"]:
                links.append(link("Archived Lean","../"+archive[key]["directory"]+"/"))
            title=pr["title"].replace("|","\\|")
            table.append(f"| {link('#'+str(n),'https://github.com/'+repo+'/pull/'+str(n))} {title} | {pr['state']} | "+" · ".join(links).replace(" | "," \\| ")+" |")
        lines.append("\n".join(table))
    outputs["catalog/submissions.md"]="\n\n".join(lines)
    lean_sources = read("evidence/lean/manifest.json")["sources"]
    outputs["catalog/lean.md"] = lean_index(records, lean_sources, packages)
    unmerged_sources = read("evidence/submissions/manifest.json")["submissions"]
    outputs["catalog/unmerged-lean.md"] = unmerged_index(unmerged_sources, lean_sources, records)
    outputs["catalog/software-history.md"] = software_index(read("data/software-submissions.json"), submissions)
    return {name: text.rstrip()+"\n" for name,text in outputs.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="write the generated Markdown")
    args = parser.parse_args()
    files = render()
    for path in (ROOT/"catalog").rglob("*.md"):
        if path.relative_to(ROOT).as_posix() not in files:
            sys.exit(f"Unlisted generated file: {path.relative_to(ROOT)}")
    for name, content in files.items():
        path = ROOT/name
        if args.write:
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_text(content)
        elif not path.is_file() or path.read_text()!=content:
            sys.exit(f"Regenerate {name} with python3 scripts/catalog.py --write")
    print(f"{len(files)} catalog pages are current.")


if __name__=="__main__":
    main()
