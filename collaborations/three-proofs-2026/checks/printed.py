"""Reconcile typeset values, metadata and links with the proof package.

Run with Poppler's pdftotext, pdffonts and pdfinfo on PATH.
All comparisons use the actual PDFs. This is not a check of the proofs.
"""
from decimal import Decimal
from pathlib import Path
import re
import subprocess
import unicodedata

base=Path(__file__).resolve().parents[1]


def output(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, encoding='utf-8').stdout


def normalize(s):
    return ' '.join(unicodedata.normalize('NFKC',s).replace('−','-').split())


def pages(name,num,links,figs):
    file=base/'papers'/(name+'.pdf')
    names=output('pdfinfo',str(file))
    assert 'Sunidhi Ashtekar and Sarvesh Kapre' in names
    data=output('pdftotext','-layout',str(file),'-').rstrip('\f').split('\f')
    assert len(data)==num
    for i,p in enumerate(data,1):
        assert not any(t in p for t in ('??','�','PLACEHOLDER','Lorem ipsum'))
        assert p.strip().splitlines()[-1].strip()==str(i), (file,i)
        assert ('Preprint' in p if i==1 else 'Ashtekar and Kapre' in p)
    assert 'Sunidhi Ashtekar Sarvesh Kapre' in normalize(data[0])
    assert '30 December 2026' in normalize(data[0])
    assert 'OpenAI Codex' in data[-1]
    urls=set(l.split()[-1] for l in output('pdfinfo','-url',str(file)).splitlines()[1:] if l)
    assert 'https://github.com/sarveshkapre/discoveries/tree/main/collaborations/three-proofs-2026' in urls
    assert 'https://creativecommons.org/licenses/by/4.0/' in urls
    assert len(urls)==links+2,(name,urls)
    assert all(x.startswith(('https://doi.org/', 'https://arxiv.org/abs/',
            'https://creativecommons.org/licenses/by/4.0/',
            'https://github.com/sarveshkapre/discoveries/tree/main/collaborations/three-proofs-2026',
            'https://oeis.org/', 'https://math.stackexchange.com/',
            'https://github.com/sarveshkapre/discoveries/tree/872aa890079484a506c0b3960df2824ed872d70f/solves/'))
            for x in urls)
    fonts=output('pdffonts',str(file)).splitlines()[2:]
    assert fonts and all(row.split()[-5]=='yes' for row in fonts)
    assert sum(len(re.findall(r'Figure \d+\.',p)) for p in data)>=figs
    print(f"{name}: {num} pages, {len(fonts)} embedded font entries, {len(urls)} distinct source links.")
    return [None]+[[normalize(l) for l in p.splitlines()] for p in data]


def log(name):
    return (base/'logs'/(name+'.txt')).read_text().splitlines()


def numeric(rows,prefix):
    return [list(map(int,r.removeprefix(prefix).split())) for r in rows if r.startswith(prefix)]


def vote_test():
    p=pages('balanced-districts',10,7,1)
    upper=numeric(p[6],'Bound ')
    expect=[(3*v-1)*min(94//v,34-2*v)+94-2*v for v in range(1,17)]
    assert upper==[expect[:8],expect[8:]]
    assert max(expect)<342
    body=(base/'proofs'/'EvenList.lean').read_text().split('def listed : List ℕ := [')[1].split(']')[0]
    want=list(map(int,body.split(',')))
    s=' '.join(p[7]).split('Their sizes are')[1].split('Proof.')[0]
    found=list(map(int,re.findall(r'\d+',s)))
    assert found==want==sorted(set(found)) and len(found)==43
    assert '250356' in ' '.join(p[8]) and any('250356, 673, 372, 1000007' in l for l in log('elections'))
    print("Matched 16 upper bounds, all 43 even optima and the million-voter example.")


def square_test():
    p=pages('square-lists',13,9,3)
    info=log('squares')
    ns=list(zip(*[tuple(map(int,l.split())) for l in info[:7]]))
    for j,key in enumerate(['n ','Triples ','Minimum H ','D0 (n) ']):
        assert numeric(p[10],key)==[list(ns[j])],(key,ns[j])
    for i,key in enumerate(['Even n ','Odd n ']):
        seq=next(l for l in info if l.startswith('Profile '+str(i))).split('[')[1].rstrip(']')
        assert numeric(p[4],key)==[list(map(int,seq.split(',')))]
    for n in [360,361,362]:
        d=next(l for l in info if l.startswith('n='+str(n)+', second=')).split('second=')[1].split(',')[0]
        assert d in ' '.join(p[4])
    assert 180**2+2*120**2+3*100**2+16*20**2==97600
    assert '97600' in ' '.join(p[1])
    print("Matched 7 small-board columns, 26 profile counts, 3 second thresholds and the area on side 419.")


def quet_test():
    p=pages('quet-oscillations',20,6,1)
    words=' '.join(p[15])
    assert 'Theorem 10.' in words
    t={r[0]:r for r in (l.split() for l in log('quet-window')) if len(r)==6 and r[0].isdigit()}
    for i,j in [('256',4),('256',3),('257',5),('257',4)]:
        assert format(Decimal(t[i][j]),'.3f') in words
    rows=[l.split() for l in p[19] if re.match(r'^\d+ \d+ 0\.\d+ ',l)]
    assert [row[0] for row in rows]==['6','12','24','36','45','60','70','100']
    actual={r[0]:r for r in (l.split() for l in log('quet-waves')) if len(r)==9 and r[0].isdigit()}
    for row in rows:
        r=actual[row[0]]
        assert row==r[:2]+[format(Decimal(r[j]),spec) for j,spec in [(4,'.9f'),(6,'.6f'),(7,'.6f')]]
    probe=next(l for l in log('quet-cutoff') if l.startswith('100 5 6 ')).split()
    assert probe[3:5]==['147','336'] and int(probe[5])<3*10**50
    for t in [probe[3],probe[4],format(Decimal(probe[7]),'.6f')]:
        assert t in ' '.join(p[19])
    assert '0.41942244' in ' '.join(p[13]) and log('quet-cutoff')[0].startswith('Product constant 0.41942244')
    print("Matched all 8 rows of Table 1, the four cutoff values, the product constant and the prefix computation.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    vote_test()
    square_test()
    quet_test()
    print("PASS")
