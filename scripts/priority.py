"""Validate one literature comparison per highlighted problem and render the same review everywhere."""
from collections import Counter
from datetime import date
from html import escape
import json
from pathlib import Path
import re
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    'earlier': 'Earlier solutions',
    'consequence': 'Direct consequences of earlier work',
    'unclear': 'Unresolved priority',
    'answer': 'Conjecture resolutions with no earlier match found',
    'advance': 'Other findings with no earlier match found',
}
DATA = 'data/priority-review.json'
BASE = 'https://github.com/sarveshkapre/discoveries/blob/main/'
SITE = 'https://sarveshkapre.com/discoveries/literature/'


def load_review(records):
    review = json.loads((ROOT / DATA).read_text())
    if set(review['verdicts']) != set(GROUPS) or not all(t.strip() for t in review['verdicts'].values()):
        raise ValueError('Check the literature review labels')
    catalog = {r['id']: r for r in records}
    ids, problems, titles = set(), set(), set()
    cutoff = date.fromisoformat(review['asOf'])
    if not re.fullmatch('[a-f0-9]{40}', review['catalogRevision']):
        raise ValueError('Missing catalog revision')
    for case in review['cases']:
        key = case['problem']
        if not re.fullmatch(r'[a-z0-9-]+', key) or key in problems:
            raise ValueError('Invalid or duplicate problem: ' + key)
        problems.add(key)
        group = case['category']
        if group not in GROUPS or not all(case[k].strip() for k in ('claim','comparison','title')):
            raise ValueError('Missing literature comparison for ' + key)
        if not all(case['search'][db].strip() for db in ('crossref','datacite')):
            raise ValueError('Missing search terms for ' + key)
        if not case['ids'] or len(set(case['ids'])) != len(case['ids']) or ids.intersection(case['ids']):
            raise ValueError('Duplicate or missing catalog entry for ' + key)
        linked = [*case['ids'], *case.get('related', [])]
        if len(set(linked)) != len(linked) or ids.intersection(linked) or set(linked) - catalog.keys():
            raise ValueError('Check related records for ' + key)
        ids.update(linked)
        if {o['id'] for o in case['outcomes']} != set(case['ids']):
            raise ValueError('Outcomes differ from catalog keys for ' + key)
        if case['catalogDate'] != catalog[case['ids'][0]]['date'] or date.fromisoformat(case['catalogDate']) > cutoff:
            raise ValueError('Check the catalog date for ' + key)
        for outcome in case['outcomes']:
            if (not outcome['description'].strip() or not outcome['title'].strip() or
                    outcome['id'] not in catalog or outcome['title'] in titles or
                    outcome['type'] not in ('proofs', 'refutations', 'extensions') or
                    (group == 'answer' and outcome['type'] == 'extensions') or
                    (group == 'advance' and outcome['type'] != 'extensions')):
                raise ValueError('Check outcome for ' + key)
            titles.add(outcome['title'])
        sources = [item['url'] for item in case['links']]
        if len(set(sources)) < 2 or len(set(sources)) != len(sources) or not all(l['label'].strip() for l in case['links']):
            raise ValueError('Check the comparison sources for ' + key)
        for url in sources + [case['work']] + [o['source'] for o in case['outcomes']]:
            target = urlsplit(url)
            if (target.scheme != 'https' or not target.hostname or target.username or target.password
                    or re.search(r'[\s<>"]', url)):
                raise ValueError('Check public source for ' + key)
    return review


def by_record(review):
    return {rid: case for case in review['cases'] for rid in case['ids'] + case.get('related', [])}


def label_for(review, case, rid):
    if rid not in case['ids'] or case['problem'] == 'lozenge-attainable-stencils':
        return 'Related literature'
    return review['verdicts'][case['category']]


def summary(review):
    groups = Counter(c['category'] for c in review['cases'])
    kept = groups['answer'] + groups['advance']
    outcomes = Counter(o['type'] for c in review['cases'] if c['category']=='answer' for o in c['outcomes'])
    return (f'Of {len(review["cases"])} cases, {kept} had no earlier match in the sources checked. '
            f'We found {groups["earlier"]} earlier solutions and {groups["consequence"]} direct consequences of earlier work. '
            f'Priority remains unclear in {groups["unclear"]} cases. '
            f'The {kept} include {outcomes["proofs"]} conjectures proved and {outcomes["refutations"]} disproved '
            f'across {groups["answer"]} problems, plus {groups["advance"]} other findings.')


def outcomes(case):
    names = {'proofs': 'Proved', 'refutations': 'Disproved'}
    return ' · '.join(names[o['type']] + ' — ' + o['title'] for o in case['outcomes'] if o['type'] != 'extensions')


def groups(review):
    for kind, label in GROUPS.items():
        cases = [c for c in review['cases'] if c['category'] == kind]
        if cases:
            yield kind, label, cases


def refs(case):
    return [{'label':'Work reviewed', 'url':case['work']}, *case['links']]


def markdown(review):
    lines = ['# Literature review', '', f'As of {review["asOf"]}. {review["scope"]}', '',
             summary(review), '', '**No earlier match found** is a search result. Historical priority remains unproven.',
             '', f'[Online review]({SITE}) · [Searches and sources]({DATA}) · '
             f'[Catalog at the start of the review]({BASE.replace("/main/", "/"+review["catalogRevision"]+"/")}data/records.json)', '']
    for kind, label, cases in groups(review):
        lines.append(f'- [{label} ({len(cases)})](#group-{kind})')
    lines.extend(['', '## How the comparisons work', ''])
    for p in review['method']:
        lines.extend([p, ''])
    for kind, label, cases in groups(review):
        lines.extend([f'<a name="group-{kind}"></a>', '', f'## {label} ({len(cases)})', ''])
        for c in cases:
            lines.extend([f'<a name="{c["problem"]}"></a>', '', '### ' + c['title'], '', c['claim'], '',
                          f'**{review["verdicts"][kind]}.** ' + c['comparison'], ''])
            if result := outcomes(c):
                lines.extend([result, ''])
            links = [f'[{r["label"]}](<{r["url"]}>)' for r in refs(c)]
            records = ' · '.join(f'[{rid}](catalog/records/{rid}.md)' for rid in c['ids'])
            lines.extend([' · '.join(links), '', f'Catalog · {c["catalogDate"]} · {records}', ''])
    return '\n'.join(lines)


def html(review):
    lines = ['<section id="priority"><h2>Literature review</h2>',
             f'<p>{escape(review["asOf"])} · <a href="{SITE}">Online index</a> · <a href="{BASE}{DATA}">Searches and sources</a></p>',
             f'<p>{escape(review["scope"])}</p><p>{escape(summary(review))}</p>']
    lines.append('<nav>' + ''.join(f'<a href="#priority-{kind}">{label} ({len(cases)})</a>'
                                    for kind, label, cases in groups(review)) + '</nav>')
    lines.extend(f'<p>{escape(p)}</p>' for p in review['method'])
    for kind, label, cases in groups(review):
        lines.append(f'<h3 id="priority-{kind}">{label} ({len(cases)})</h3>')
        for c in cases:
            links = [f'<a href="{escape(r["url"])}">{escape(r["label"])}</a>' for r in refs(c)]
            links.extend(f'<a href="#{rid}">Record{(" " + str(n)) if len(c["ids"]) > 1 else ""}</a>'
                         for n,rid in enumerate(c['ids'],1))
            result = f'<p><small>{escape(outcomes(c))}</small></p>' if outcomes(c) else ''
            lines.append(f'<article id="review-{c["problem"]}"><h4>{escape(c["title"])}</h4>'
                         f'{escape(c["claim"])}<p><strong>{escape(review["verdicts"][kind])}.</strong> {escape(c["comparison"])}</p>{result}'
                         f'<small>Catalog · {c["catalogDate"]} · {" · ".join(links)}</small></article>')
    return '\n'.join(lines + ['</section>'])
