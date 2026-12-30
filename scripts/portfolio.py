"""Render the portable report and reconcile a Sites checkout with reviewed archive data."""
import argparse
from collections import Counter
from html import escape as e
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.parse import quote, unquote, urljoin

import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import priority

BASE = 'https://github.com/sarveshkapre/discoveries'
JOINT = Path('collaborations/manuscripts.md')
PROJECTS = {'left-to-solve':'lefttosolve2/open-math-agents','small-circuits':'open-goat/pequalnp-proofs',
            'crypto-conjura':'crypto-conjura/crypto-conjura.github.io'}


def read(path):
    return json.loads((ROOT/path).read_text())


def encode(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False)+'\n'


JOINT_BUNDLE = 'collaborations/three-proofs-2026'
BUNDLE_PAPERS = {'quet-oscillations', 'square-lists', 'balanced-districts'}


def joint_index():
    source = (ROOT/JOINT).read_text()
    rows = []
    for line in source.splitlines():
        if not line.startswith('| ['):
            continue
        _, name, claim, status, _ = line.split('|')
        title, path = re.fullmatch(r'\[([^]]+)\]\(([^)]+)\)', name.strip()).groups()
        if re.fullmatch(r'https://hexagonmath\.org/pdf/\d{4}\.\d+v\d+', path):
            url = path
        else:
            pdf = (ROOT/JOINT.parent/path).resolve()
            joint_supplements = {ROOT/'collaborations'/name/'paper.pdf' for name in (
                'switkay-divisor-maxima', 'panurge-union-thresholds')}
            joint_bundle = {ROOT/JOINT_BUNDLE/'papers'/(slug+'.pdf') for slug in BUNDLE_PAPERS}
            if not (pdf in joint_bundle or pdf.is_relative_to(ROOT/JOINT.parent/"sunidhiashtekar/manuscripts") or pdf in joint_supplements) or not pdf.is_file() or pdf.suffix != '.pdf':
                raise ValueError(path)
            url = f'{BASE}/blob/main/'+quote(pdf.relative_to(ROOT).as_posix())
        plain = lambda s: re.sub(r'\[([^]]+)\]\([^)]+\)',r'\1',s.strip()).replace('*','')
        references = []
        for label, href in re.findall(r'\[([^]]+)\]\((https://[^)]+)\)', status):
            if label == 'Complete Lean proof':
                proof = re.fullmatch(re.escape(BASE) + r'/tree/[a-f0-9]{40}/(collaborations/[a-z0-9-]+)', href)
                if not proof or url != f'{BASE}/blob/main/{proof[1]}/paper.pdf':
                    raise ValueError('Check the proof package for '+title)
                references.append(dict(label=label, url=href))
            elif label == 'Lean proof package':
                if (path.startswith('https:') or pdf not in joint_bundle
                        or not re.fullmatch(re.escape(BASE) + r'/tree/[a-f0-9]{40}/' + JOINT_BUNDLE, href)):
                    raise ValueError('Check the joint Lean package for '+title)
                references.append(dict(label=label, url=href))
            elif label == 'Preprint DOI':
                match = re.fullmatch(r'https://doi\.org/(10\.5281/zenodo\.\d+)', href)
                if not match or path.startswith('https:') or pdf not in joint_supplements:
                    raise ValueError('Check joint preprint DOI for '+title)
                if 'doi = {'+match[1]+'}' not in pdf.with_name('citation.bib').read_text():
                    raise ValueError('Joint DOI differs from the paper citation for '+title)
                references.append(dict(label=label, url=href))
            elif href == 'https://mathworld.wolfram.com/TotientFunction.html':
                if url != 'https://hexagonmath.org/pdf/2612.02248v1':
                    raise ValueError('Check the cited squared-totient edition')
                references.append(dict(label=label, url=href))
            elif re.fullmatch(r'https://(?:hexagonmath\.org/\d{4}\.\d+v\d+|github\.com/sunidhiashtekar/discoveries/tree/[a-f0-9]{40}/manuscripts/[a-z0-9/-]+|palomar-registry\.org/entry\.html\?id=PALOMAR-[0-9-]+&version=\d+)', href):
                references.append(dict(label=label, url=href))
        rows.append(dict(title=title, url=url,
                         summary=plain(claim), status=plain(status.split(' [')[0]),
                         **({'references': references} if references else {})))
    if not rows or len({r['url'] for r in rows})!=len(rows) or f'{len(rows)} joint' not in source:
        raise ValueError('Review joint manuscript inventory')
    return rows


def group(r):
    if r['id'].startswith(('lts-','oeis-')):
        return 1
    return {'Mathematics':0,'Complexity':2,'Cryptography':3,'Engineering':4}[r['domain']]


def software_dois(papers):
    """Use the verified software records only. A cited paper may also have a Zenodo DOI."""
    software = read('data/software-dois.json')
    for slug, doi in software.items():
        if slug not in papers or not re.fullmatch(r'10[.]5281/zenodo[.][0-9]+', doi):
            raise ValueError('Check software deposit for '+slug)
        if f'(https://doi.org/{doi})' not in (ROOT/'solves'/slug/'README.md').read_text():
            raise ValueError('Check software DOI in README for '+slug)
    if len(set(software.values())) != len(software):
        raise ValueError('A software version DOI cannot identify multiple studies')
    return software


def alphaxiv_editions(papers, joint, standalone):
    """Only verified public AI Track pages for the exact archived PDF."""
    links = {}
    rows = {row['url']: row for row in joint}
    sources = set()
    digests = set()
    for slug, entry in read('data/alphaxiv.json').items():
        url = entry['url']
        if not re.fullmatch(r'https://www[.]alphaxiv[.]org/abs/[0-9]{4}[.][A-Za-z0-9._-]+', url):
            raise ValueError('Check public alphaXiv edition for '+slug)
        if url in links.values():
            raise ValueError('Duplicate alphaXiv edition for '+slug)
        if not re.fullmatch('[0-9a-f]{64}', entry['sha256']):
            raise ValueError('Invalid manuscript digest for '+slug)
        if entry['sha256'] in digests:
            raise ValueError('Duplicate manuscript PDF for '+slug)
        digests.add(entry['sha256'])
        if 'source' in entry:
            source = entry['source']
            if source not in rows or source in sources or not slug.startswith('joint-') or slug in papers:
                raise ValueError('Review joint source for '+slug)
            sources.add(source)
            # One canonical preprint is hosted at a versioned Hexagon URL.
            # The older local manuscript covers a different scope.
            # joint_index has already validated the exact local file, including
            # coauthored papers outside the original manuscript directory.
            prefix = f'{BASE}/blob/main/collaborations/'
            if source.startswith(prefix):
                pdf = ROOT/'collaborations'/unquote(source[len(prefix):])
                if entry['sha256'] != sha256(pdf.read_bytes()).hexdigest():
                    raise ValueError('Reconcile joint edition for '+slug)
            elif not re.fullmatch(r'https://hexagonmath[.]org/pdf/[0-9]{4}[.][0-9]+v[0-9]+', source):
                raise ValueError('Require a pinned external edition')
            rows[source].setdefault('references', []).append(dict(label='alphaXiv AI Track',url=url))
        elif slug in standalone:
            # A DOI preprint is cited separately from the solves/ gallery and software deposits.
            if slug in papers or slug.startswith('joint-') or not re.fullmatch('[a-z0-9-]+', slug):
                raise ValueError('Invalid standalone slug '+slug)
            if not re.fullmatch(r'10[.]5281/zenodo[.][0-9]+', entry['preprint_doi']):
                raise ValueError('Check preprint DOI for '+slug)
        elif slug not in papers:
            raise ValueError('Unknown manuscript '+slug)
        elif entry['sha256'] != sha256((ROOT/'solves'/slug/'paper.pdf').read_bytes()).hexdigest():
            raise ValueError('Reconcile the alphaXiv version before replacing '+slug)
        links[slug] = url
    return links


def preprint_dois(papers, records, alphaxiv, reserved):
    """Keep the cited edition separate from its software and other deposits."""
    catalog = {r['id']: r['links'] for r in records}
    by_slug = {}
    for slug, title in papers.items():
        folder = ROOT/'solves'/slug
        source = read(folder/'source.json')
        edition = source.get('paper', {})
        if 'alphaxiv' in edition and edition['alphaxiv'] != alphaxiv.get(slug):
            raise ValueError('Check the archived alphaXiv URL for '+slug)
        doi = edition.get('doi')
        if doi is None:
            continue
        if (not re.fullmatch(r'10[.]5281/zenodo[.][0-9]+', doi) or doi in reserved or doi in by_slug.values()
                or edition['title'] != title or edition['sha256'] != sha256((folder/'paper.pdf').read_bytes()).hexdigest()
                or 'doi = {'+doi+'}' not in (folder/'citation.bib').read_text()):
            raise ValueError('Reconcile the preprint DOI and archived edition for '+slug)
        link = dict(label='Zenodo preprint', url='https://doi.org/'+doi)
        if not source['records'] or any(link not in catalog[key] for key in source['records']):
            raise ValueError('Check the preprint DOI in the catalog for '+slug)
        by_slug[slug] = doi
    return by_slug


def paper_url(slug):
    source = ROOT / 'solves' / slug / 'source.json'
    if source.is_file() and read(source).get('site_pending'):
        return f'{BASE}/tree/main/solves/{slug}/'
    return f'https://sarveshkapre.com/papers/{slug}/'


def edition_index(papers, joint, links):
    lines = ['# alphaXiv editions', '',
             'Each link opens the AI Track preprint. The original paper pages retain the proof scope, credits and review status.', '',
             '## Sarvesh Kapre', '']
    for slug, title in papers.items():
        if slug in links:
            lines.append(f'- [{title}]({links[slug]}) · [Paper and proofs]({paper_url(slug)})')
    joint_lines = []
    for row in joint:
        for ref in row.get('references', []):
            if ref['label'] == 'alphaXiv AI Track':
                evidence = ''.join(f' · [{r["label"]}]({r["url"]})' for r in row['references']
                                   if r['label'] == 'Complete Lean proof')
                joint_lines.append(f'- [{row["title"]}]({ref["url"]}) · [Source PDF]({row["url"]}){evidence}')
    if joint_lines:
        lines.extend(['', '## Sunidhi Ashtekar and Sarvesh Kapre', '', *joint_lines])
    return '\n'.join(lines)+'\n'


def reading_editions(papers):
    """Pair each optional reading copy with the original it explains."""
    copies = {}
    for slug, entry in read('data/reading-editions.json').items():
        if slug not in papers or not re.fullmatch(r'[a-z0-9-]+', slug):
            raise ValueError('Unknown reading edition: '+slug)
        date = entry['date']
        if not re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2}', date):
            raise ValueError('Check reading edition date for '+slug)
        original = ROOT/'solves'/slug/'paper.pdf'
        copy = original.with_name(f'reading-{date}.pdf')
        if (sha256(original.read_bytes()).hexdigest() != entry['original'] or
                sha256(copy.read_bytes()).hexdigest() != entry['sha256'] or
                entry['original'] == entry['sha256']):
            raise ValueError('Recheck reading edition against its source for '+slug)
        copies[slug] = copy.relative_to(ROOT).as_posix()
    return copies


def paper_gallery(md, links, readings, preprints, citations):
    md = re.sub(r' · <a href="https://mathworld[.]wolfram[.]com/[A-Za-z-]+[.]html">MathWorld citation</a>', '', md)
    md = re.sub(r' · <a href="solves/[a-z0-9-]+/reading-[0-9-]+[.]pdf">Reading edition</a>', '', md)
    # Keep all existing links, captions and credited work in each gallery cell.
    md = re.sub(r' · <a href="https://www[.]alphaxiv[.]org/abs/[^"]+">alphaXiv AI Track</a>', '', md)
    for slug in sorted(links.keys() | readings.keys() | preprints.keys()):
        start = md.index(f'<img src="solves/{slug}/preview.png"')
        end = md.index('</p>', start)
        if end > md.index('</td>', start):
            raise ValueError('Check gallery cell for '+slug)
        extra = ''
        # One older entry uses its Hexagon preprint as the primary link.
        existing = re.findall(r'<a href="(https://hexagonmath[.]org/[^"]+)">', md[start:end])
        if existing and existing != [preprints.get(slug)]:
            raise ValueError('Reconcile Hexagon gallery link for '+slug)
        if slug in preprints and not existing:
            extra += f' · <a href="{e(preprints[slug])}">Hexagon preprint</a>'
        if slug in readings:
            extra += f' · <a href="{e(readings[slug])}">Reading edition</a>'
        if slug in links:
            extra += f' · <a href="{e(links[slug])}">alphaXiv AI Track</a>'
        if slug in citations:
            extra += f' · <a href="{e(citations[slug])}">MathWorld citation</a>'
        md = md[:end] + extra + md[end:]
    return md


def report(records, submissions, joint, papers, date, software, alphaxiv, readings, standalone, preprints, citations, credits, paper_dois, review):
    reviews = priority.by_record(review)
    headings = ['Mathematics and counterexamples','Sequences and community Lean proofs',
                'Circuit and computational complexity','Cryptography and information theory',
                'Experiments and engineering']
    counts = Counter(p['state'] for rows in submissions.values() for p in rows)
    output = ['''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Research contributions · Sarvesh Kapre</title>
<style>
:root{color-scheme:light;--paper:#fcfbf8;--ink:#21242a;--muted:#505a67;--link:#24538d;--line:#dcdedc}
:root[data-theme=dark]{color-scheme:dark;--paper:#101012;--ink:#efefed;--muted:#b9bec7;--link:#aac7ff;--line:#35363b}
body{margin:auto;padding:2rem clamp(1rem,4vw,3rem);max-width:60rem;background:var(--paper);color:var(--ink);font: .94rem/1.52 system-ui,sans-serif;overflow-wrap:anywhere}
h1,h2{font:400 1.5rem/1.2 Georgia,serif;letter-spacing:-.025em}h1{font-size:clamp(1.9rem,4vw,2.5rem);margin:.65rem 0}
h2{margin:2rem 0 .6rem}p{margin:.5rem 0;color:var(--muted)}a{color:var(--link);text-underline-offset:.18em}
nav{display:flex;gap:.5rem 1.3rem;flex-wrap:wrap;margin:1.3rem 0;font-size:.87rem}
ul{padding-left:1.15rem;margin:0}li{padding:.6rem 0;border-bottom:1px solid var(--line);break-inside:avoid}
li::marker,small{color:var(--muted)}li>a:first-child{font-weight:600;text-decoration:none}li>a:hover{text-decoration:underline}
small{font-size:.82rem}button{font:inherit;color:var(--link);background:none;border:0;cursor:pointer;float:right}
article{padding:.85rem 0;border-bottom:1px solid var(--line);break-inside:avoid}h4{margin:0 0 .3rem;font-size:1.02rem}h3{margin:1.6rem 0 .25rem}article p{margin:.28rem 0}article:target,li:target{border-inline-start:2px solid var(--link);padding-inline-start:.75rem}
@media print{body{color:black;background:white;font-size:10pt;padding:0}a,small,p{color:black}nav,button{display:none}h2{break-after:avoid}}
</style>
<script>try{if(localStorage.getItem('sarvesh-color-scheme')==='dark')document.documentElement.dataset.theme='dark'}catch{}</script>
<main id="top"><button type="button" onclick="const root=document.documentElement;root.dataset.theme=root.dataset.theme==='dark'?'light':'dark';try{localStorage.setItem('sarvesh-color-scheme',root.dataset.theme)}catch{}">Light / Dark</button>
<a href="https://sarveshkapre.com/">Sarvesh Kapre</a><h1>Research contributions</h1>''',
        f'<p>{date} · {len(records)} catalog records · {sum(counts.values())} community PRs as of {read("upstream.json")["as_of"]} ({counts["merged"]} merged, {counts["open"]} open, {counts["closed"]} closed without merge).</p>',
        '<p>Each title opens the question, attribution and review status. Where only the original sources are linked, the checks are author-reported. Community updates describe the wider problem. The status beside each entry applies to Kapre’s contribution.</p>',
        f'<p>{e(credits["summary"])} <a href="{e(credits["url"])}">Proof credits ({e(credits["date"])})</a></p>',
        f'<p><a href="#priority">Literature review</a> · {e(priority.summary(review))} Priority remains provisional.</p>',
        '<nav>'+''.join(f'<a href="#group-{i}">{h}</a>' for i,h in enumerate(headings))+
        f'<a href="#papers">Papers</a><a href="#joint">Joint manuscripts</a><a href="{BASE}/pulls">Pending repository work</a></nav>']
    for i,h in enumerate(headings):
        items = sorted((r for r in records if group(r)==i),key=lambda r:r['date'],reverse=True)
        output.append(f'<section><h2 id="group-{i}">{h} <small>({len(items)})</small></h2><ul>')
        for r in items:
            rid = r['id']
            links = [f'<a href="{e(l["url"])}">{e(l["label"])}</a>' for l in r['links']
                     if re.search(r'Lean|preprint|^paper$|PR #|journal PDF|^Proof and scope|^Trial data|^Evidence|^Checks|^GitHub submission|^Research note|^Verification package|^Submitted witnesses|^Finite proof|^Progression proof|^Draft PR|^Certificates|^Computation|^Data and checks|^Growth proof and checks$|^Zenodo software archive$',l['label'],re.I)][:2]
            # Keep the registration alongside the paper and proof, with its scope.
            links.extend(f'<a href="{e(l["url"])}">{e(l["label"])}</a>' for l in r['links']
                         if l['label'].startswith('Palomar') and l['url'].startswith('https://palomar-registry.org/entry.html?'))
            if case := reviews.get(rid):
                links.append(f'<a href="#review-{case["problem"]}">{e(priority.label_for(review, case, rid))}</a>')
            meta = ' · '.join([e(r['kind']),e(r['status']),*links])
            update = ''
            if follow := r.get('followUp'):
                sources = ' · '.join(f'<a href="{e(l["url"])}">{e(l["label"])}</a>' for l in follow['links'])
                update = f'<br><small><strong>Community update.</strong> {e(follow["text"])} {sources}</small>'
            output.append(f'<li id="{rid}"><a href="{BASE}/blob/main/catalog/records/{rid}.md">{e(r["title"])}</a> — {e(r["result"])} <small>{meta}</small>{update}</li>')
        output.append('</ul></section>')
    output.append(priority.html(review))
    output.append('<h2 id="papers">Papers and research notes</h2><ul>')
    for slug,title in papers.items():
        source = ROOT / 'solves' / slug / 'source.json'
        url = paper_url(slug)
        label = 'Code archive' if source.is_file() and read(source).get('software_kind') == 'code' else 'Lean archive'
        proof = (f' · <a href="https://doi.org/{software[slug]}">{label}</a>'
                 if slug in software else '')
        if slug in readings:
            proof = f' · <a href="{BASE}/blob/main/{readings[slug]}">Reading edition</a>' + proof
        if slug in paper_dois:
            proof += f' · <a href="https://doi.org/{paper_dois[slug]}">Preprint DOI</a>'
        if slug in alphaxiv:
            proof += f' · <a href="{e(alphaxiv[slug])}">alphaXiv AI Track</a>'
        registry = read(source).get('registry') if source.is_file() else None
        if registry:
            proof += f' · <a href="{e(registry["url"])}">Palomar</a>'
        if slug in preprints:
            proof += f' · <a href="{e(preprints[slug])}">Hexagon</a>'
        if slug in citations:
            proof += f' · <a href="{e(citations[slug])}">MathWorld citation</a>'
        output.append(f'<li><a href="{url}">{e(title)}</a> · <a href="{BASE}/blob/main/solves/{slug}/paper.pdf">PDF</a>{proof}</li>')
    for slug, entry in standalone.items():
        output.append(f'<li><a href="https://sarveshkapre.com/papers/{slug}/">{e(entry["title"])}</a>'
                      f' · <a href="https://doi.org/{entry["preprint_doi"]}">Zenodo DOI</a>'
                      f' · <a href="{e(alphaxiv[slug])}">alphaXiv AI Track</a></li>')
    output.append('<li><a href="https://doi.org/10.5281/zenodo.22922">Advanced Security Guard with PIR Sensor for Commercial and Residential Use</a> · Coauthored journal article, 2014</li></ul>')
    output.append(f'<h2 id="joint">Joint manuscripts and verification notes</h2><p>Sunidhi Ashtekar and Sarvesh Kapre · {len(joint)} works listed separately. <a href="{BASE}/blob/main/{JOINT}">Prior work, proofs and editorial history</a></p><ul>')
    for r in joint:
        refs = ''.join(f' · <a href="{e(link["url"])}">{e(link["label"])}</a>' for link in r.get('references', []))
        output.append(f'<li><a href="{e(r["url"])}">{e(r["title"])}</a> — {e(r["summary"])} <small>{e(r["status"])}{refs}</small></li>')
    output.append(f'</ul><nav><a href="#top">Back to top</a><a href="{BASE}/blob/main/catalog/submissions.md">PR register</a><a href="{BASE}/blob/main/catalog/lean.md">Lean sources</a><a href="{BASE}/blob/main/catalog/software-history.md">Software history</a></nav></main></html>')
    return '\n'.join(output)+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site',type=Path)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    records=read('data/records.json')+read('data/open-submissions.json')
    prs=read('data/submissions.json')
    upstream=read('upstream.json')
    stamp=upstream['as_of']
    credits=upstream['left_to_solve']
    if credits['url'] != 'https://lefttosolve.com/a/sarveshkapre' or credits['date'] > stamp:
        raise ValueError('Check the dated Left to Solve profile')
    joint=joint_index()
    md=(ROOT/'README.md').read_text()
    figures=re.findall(r'<img src="solves/([^/]+)/preview.png" alt="First page of ([^"]+)"',md)
    papers=dict(figures)
    if len(figures)!=len(papers) or set(papers)!={p.parent.name for p in ROOT.glob('solves/*/paper.pdf')}:
        raise ValueError('Paper gallery differs from archived manuscripts')
    if f'{len(joint)} coauthored' not in md:
        raise ValueError('Update the joint manuscript count')
    software = software_dois(papers)
    standalone = {slug: v for slug, v in read('data/alphaxiv.json').items() if 'preprint_doi' in v}
    dois = {'https://doi.org/'+v['preprint_doi'] for v in standalone.values()}
    cited = {link['url'] for r in records for link in r['links'] if link['label']=='Zenodo preprint'}
    if len(dois)!=len(standalone) or not dois <= cited or any('source' in v for v in standalone.values()):
        raise ValueError('Check standalone preprint references against the catalog')
    alphaxiv = alphaxiv_editions(papers, joint, standalone)
    reserved = set(software.values()) | {v['preprint_doi'] for v in standalone.values()}
    reserved.update(ref['url'].removeprefix('https://doi.org/') for row in joint
                    for ref in row.get('references', []) if ref['label'] == 'Preprint DOI')
    paper_dois = preprint_dois(papers, records, alphaxiv, reserved)
    all_solo = papers | {slug: v['title'] for slug,v in standalone.items()}
    readings = reading_editions(papers)
    preprints = read('data/preprints.json')
    if (preprints.keys() - papers.keys() or
            any(not re.fullmatch(r'https://hexagonmath[.]org/\d{4}[.]\d{5}v[1-9]\d*', u) for u in preprints.values()) or
            len({u.rsplit('v', 1)[0] for u in preprints.values()}) != len(preprints)):
        raise ValueError('Check Hexagon paper identifiers and versions')
    citations = read('data/mathworld.json')
    if (citations.keys() - preprints.keys() or
            any(not re.fullmatch(r'https://mathworld[.]wolfram[.]com/[A-Za-z-]+[.]html', u) for u in citations.values())):
        raise ValueError('Check MathWorld citations against the public preprints')
    edition_date = max([stamp, *(r['date'] for r in records),
                        *(entry['date'] for entry in read('data/reading-editions.json').values())])
    review = priority.load_review(records)
    edition_date = max(edition_date, review['asOf'])
    notice = '<!-- literature-review -->\n' + priority.summary(review) + ' A search cannot establish priority.\n<!-- /literature-review -->'
    md, count = re.subn(r'<!-- literature-review -->.*?<!-- /literature-review -->', notice, md, flags=re.S)
    if count != 1:
        raise ValueError('Expected exactly one literature review summary in README.md')
    html=report(records,prs,joint,papers,edition_date,software,alphaxiv,readings,standalone,preprints,citations,credits,paper_dois,review)
    outputs={ROOT/'research-report.html':html, ROOT/'PRIORITY.md':priority.markdown(review), ROOT/'README.md':paper_gallery(md, {s:u for s,u in alphaxiv.items() if s in papers}, readings, preprints, citations),
             ROOT/'ALPHAXIV.md':edition_index(all_solo, joint, alphaxiv)}
    if args.site:
        site=args.site.resolve()
        snapshot=read(site/'content/research-record.json')
        for project,repo in PROJECTS.items():
            def states(rows):
                return sorted((r['number'],r['state'],r.get('merged')) for r in rows)
            if states(snapshot[project])!=states(prs[repo]):
                raise ValueError('Reconcile public PR snapshot for '+repo+' before release')
        snapshot['checked']=stamp
        outputs[site/'content/priority-review.json']=encode(review)
        outputs[site/'content/left-to-solve.json']=encode(credits)
        # DOI-only preprints use the same page template as coauthored papers.
        path = site/'content/manuscript-editions.json'
        manuscripts = read(path)
        extras = {m['slug']: m for m in manuscripts if m.get('doi')}
        if standalone.keys() - extras.keys():
            raise ValueError('Missing standalone manuscript on site')
        for slug, m in extras.items():
            refs = [r for r in m.get('references', []) if r['label'] != 'alphaXiv AI Track']
            if slug in standalone:
                entry = standalone[slug]
                pdf = site/'public/papers'/slug/'paper.pdf'
                if (m['title'] != entry['title'] or m['doi'] != entry['preprint_doi']
                        or m['record'] != 'https://doi.org/'+m['doi'] or m['sha256'] != entry['sha256']
                        or sha256(pdf.read_bytes()).hexdigest() != entry['sha256']):
                    raise ValueError('Check standalone preprint edition for '+slug)
                refs.append(dict(label='alphaXiv AI Track',url=alphaxiv[slug]))
            m['references'] = refs
        outputs[path] = encode(manuscripts)
        editions = read(site/'content/papers.json')
        if len(editions)!=len(papers) or set(papers)!={p['slug'] for p in editions}:
            raise ValueError('Reconcile site publication list')
        registry = {r['url']: r for r in read(site/'content/contribution-registry.json')}
        for paper in editions:
            slug=paper['slug']
            if paper.get('hexagon') and paper['hexagon'] != preprints.get(slug):
                raise ValueError('Reconcile Hexagon version for '+slug)
            if slug in preprints:
                paper['hexagon'] = preprints[slug]
            if paper.get('citedBy') and paper['citedBy'] != citations.get(slug):
                raise ValueError('Reconcile MathWorld citation for '+slug)
            if slug in citations:
                paper['citedBy'] = citations[slug]
            proof = read(f'solves/{slug}/source.json').get('registry')
            if proof or paper.get('palomar'):
                # A URL somewhere in the report cannot establish which paper it verifies.
                record = registry.get(proof['url']) if proof else None
                if (not record or proof['id'] != record['id'] or
                        sorted(proof['statements']) != sorted(record['statements']) or
                        paper.get('palomar') not in (None, proof['url'])):
                    raise ValueError('Reconcile Palomar proof for '+slug)
                paper['palomar'] = proof['url']
                paper['palomarTheoremCount'] = len(record['statements'])
            if slug in alphaxiv:
                paper['alphaXiv'] = alphaxiv[slug]
            else:
                paper.pop('alphaXiv', None)
            if paper.get('doi') and paper['doi'] != paper_dois.get(slug):
                raise ValueError('Reconcile the site preprint DOI for '+slug)
            if slug in paper_dois:
                paper['doi'] = paper_dois[slug]
            doi = software.get(slug)
            if paper.get('softwareDoi') and paper['softwareDoi'] != doi:
                raise ValueError('Reconcile the software DOI for '+slug)
            if doi:
                if doi == paper.get('doi') or doi in (paper.get('journal') or {}).get('url',''):
                    raise ValueError('Check the separate paper citation for '+slug)
                paper['softwareDoi'] = doi
                if read(f'solves/{slug}/source.json').get('software_kind') == 'code':
                    paper['softwareKind'] = 'code'
            # A reading copy must never become the bibliographic PDF.
            if slug in readings:
                copy = ROOT/readings[slug]
                path = f'/papers/{slug}/{slug}-{copy.name}'
                target = site/('public'+path)
                if args.write and not target.exists():
                    target.write_bytes(copy.read_bytes())
                if not target.is_file() or target.read_bytes() != copy.read_bytes():
                    raise ValueError('Check reading PDF on site for '+slug)
                paper['readingEdition'] = path
            else:
                paper.pop('readingEdition', None)
            current=paper['editions'][0]
            pdf=(ROOT/f'solves/{slug}/paper.pdf').read_bytes()
            if sha256(pdf).hexdigest()!=current['sha256']:
                raise ValueError('Archive PDF digest differs for '+slug)
            if 'archivePdf' in current:
                pinned=paper['github'].replace('github.com/', 'raw.githubusercontent.com/').replace('/tree/','/')+'/paper.pdf'
                if pinned!=current['archivePdf'] or not re.fullmatch(
                    r'https://raw\.githubusercontent\.com/sarveshkapre/discoveries/[a-f0-9]{40}/solves/'+re.escape(slug)+r'/paper\.pdf',pinned):
                    raise ValueError('Check pinned archive edition for '+slug)
            elif (site/f'public/papers/{slug}/{slug}.pdf').read_bytes()!=pdf:
                raise ValueError('Check paper edition for '+slug)
        # A staged site with all current editions should never send readers
        # back to a temporary repository location in the generated report.
        pending = sorted(slug for slug in papers if read(f'solves/{slug}/source.json').get('site_pending'))
        if pending:
            raise ValueError('Reconcile site_pending for matching editions before publishing: ' + ', '.join(pending))
        outputs[site/'content/papers.json'] = encode(editions)
        for url in registry:
            if e(url) not in html:
                raise ValueError('Missing Palomar record in report: ' + url)
        old=read(site/'content/contribution-catalog.json')
        existing={r['id']:r for r in old}
        canonical={r['id']:r for r in records}
        if existing.keys()-canonical.keys():
            raise ValueError('Unreconciled website records')
        rows=[]
        for key in dict.fromkeys([*existing,*canonical]):
            prev=existing.get(key,{})
            r=canonical[key]
            row={**prev,**r}
            if 'followUp' not in r:
                row.pop('followUp',None)
            # Preserve landing pages, inline links and local display labels.
            # Match public equivalents of root-relative links while retaining site labels.
            links={l['url']:l for l in prev.get('links',[])}
            local={urljoin('https://sarveshkapre.com/', path) for path in links if path.startswith('/')}
            for link in r['links']:
                # Keep old workspace addresses out of the website export.
                if re.search(r'[.]workspace-[0-9]+[.]chatgpt[.]site/', link['url']):
                    continue
                if link['url'] not in local:
                    links.setdefault(link['url'],link)
            row['links']=list(links.values())
            rows.append(row)
        ledger=read(site/'content/discoveries.json')
        for key,entry in ledger.items():
            r=canonical[key]
            if entry['stage']=='candidates' and r['status'] in ('Closed without merge','Merged reduction','Merged proof'):
                raise ValueError('Reassess discovery stage for '+key)
        # Other collaborations can have their own pages and bylines on the website.
        # Keep them out of this two-author bibliography and preserve them on the site.
        joint_urls = {r['url'] for r in joint}
        site_only = [r for r in read(site/'content/joint-manuscripts.json')
                     if r.get('slug') and r.get('authors') and r['url'] not in joint_urls]
        outputs.update({site/'content/research-record.json':encode(snapshot),
                        site/'content/contribution-catalog.json':encode(rows),
                        site/'content/joint-manuscripts.json':encode(site_only + joint),
                        site/'public/research-report.html':html})
    for p,content in outputs.items():
        if args.write:
            p.write_text(content)
        elif not p.exists() or p.read_text()!=content:
            raise ValueError('Out of date: '+p.name)
    print(f'{len(records)} catalog entries, {len(all_solo)} solo manuscripts and {len(joint)} joint works reconciled.')


if __name__=='__main__':
    main()
