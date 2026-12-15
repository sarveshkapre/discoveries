"""Check the output of the 13-point coloring census. Standard Python 3."""
from collections import defaultdict
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import argparse
import csv
import json

ROOT_COUNT = 1165667
ROOT_DIGEST = '339e482906d42e4b0d81e0b386a7f9e80c05de8c9ce01290cdeca5051281c8d6'
SOURCE_DIGEST = '011f3a5efa8018cb7ce21c2ced935604a8b9f60e52fd3373553fdb8719f99fc7'
PARTS = 512
COLS = ['t','blocks','designs','trials','largest_trial','labeled','deletions','extensions']
GROUP = factorial(13)


def check(condition, what):
    if not condition:
        raise ValueError(what)


def digest(path):
    h = sha256()
    with path.open('rb') as stream:
        for buf in iter(lambda:stream.read(1 << 18), b''):
            h.update(buf)
    return h.hexdigest()


def parse(data, part):
    """Check formats and the two independent marginals for one file."""
    lines = data.splitlines()
    check(lines and lines[-1]=='done','truncation')
    if part is None:
        lo,hi=0,8
        for t in range(8):
            tok=lines.pop(0).split()
            check(len(tok)==7 and tok[0]=='AUGMENT' and tok[3]=='admissible'
                  and tok[1]==str(t) and tok[5]=='children'
                  and int(tok[2])>=int(tok[4])>=int(tok[6])>0, 'prefix record')
    else:
        lo,hi=9,26
        check(lines.pop(0)==f'SETTINGS {part} {PARTS} {len(range(part,ROOT_COUNT,PARTS))}',
              'shard header')
    rows={}
    support={}
    for line in lines[:-1]:
        kind,*values=line.split()
        check(all(w.isdecimal() and len(w)<=32 for w in values),'nonnumeric column')
        v=list(map(int,values))
        if kind=='row':
            t,m,c,a,b,w,i,e=v
            check(lo<=t<=hi and 1<=m<=78 and t<=m<=78-2*t and
                  (t,m) not in rows and not support, 'row identity')
            check(c<=w<=c*GROUP and max(c,c+b-1)<=a<=c*b and b<=min(100000,a),
                  'row sizes or trial statistics')
            check((t==0 and i==0) or (t>0 and w<=i<=t*w),'incoming mass')
            rows[t,m]=[c,a,b,w,i,e]
        elif kind=='support':
            p,c,w=v
            check(p==len(support) and c<=w<=c*GROUP,'support histogram')
            support[p]=[c,w]
        else:
            raise ValueError('unknown line')
    check(len(support)==14,'support coverage')
    for j,col in enumerate([0,3]):
        check(sum(v[col] for v in rows.values())==sum(v[j] for v in support.values()),
              'inconsistent marginals')
    return rows,support


def collect(prefix,shards,verify_hashes=None):
    table=defaultdict(lambda:[0]*6)
    covered=defaultdict(lambda:[0,0])
    hashes=[]
    for i,path in [(None,prefix)]+[(i,shards/f'{i:03d}.txt') for i in range(PARTS)]:
        raw=path.read_bytes()
        h=sha256(raw).hexdigest()
        if verify_hashes is not None:
            check(verify_hashes.get(path.name)==h, path.name+' checksum')
        hashes.append([h,path.name])
        rows,support=parse(raw.decode('ascii'),i)
        for key,v in rows.items():
            for j,x in enumerate(v):
                if j==2:
                    table[key][j]=max(table[key][j],x)
                else:
                    table[key][j]+=x
        for key,v in support.items():
            for j,x in enumerate(v):
                covered[key][j]+=x
    return dict(table),dict(covered),hashes


def audit(table,covered):
    """All weights are exact integers, including the extension audit."""
    total=[0]*27
    attempts=mass=flags=worst=0
    for (t,m),(c,a,b,w,i,e) in sorted(table.items()):
        check(c>0 and i==e, ('deletion and extension counts',t,m,i,e))
        check(t<=m<=78-2*t and c<=w<=c*GROUP and max(c,c+b-1)<=a<=c*b and
              1<=b<=min(a,100000),'aggregate bounds')
        check((t==0 and i==0) or (t>0 and w<=i<=t*w),'aggregate deletion mass')
        if t and m==78-2*t:
            check(i==t*w, 'all-triple deletion mass')
        total[t]+=c
        attempts+=a
        mass+=w
        flags+=i
        worst=max(worst,b)
    check(total[:9]==[1,11,45,149,572,3004,19926,152254,1165667], 'initial layers')
    check(sum(total)==8764098352+1, 'Mousa, Appendix A, Table 2, rank 3, plus the single line')
    check(sum(v[0] for v in covered.values())==sum(total) and
          sum(v[1] for v in covered.values())==mass,'aggregate marginals')
    check(set(covered)==set(range(14)),'support indices')
    for p in covered:
        c,w = covered[p]
        check(0<=c<=w<=c*GROUP and w%comb(13,p)==0,('support counts',p))
    orders=[]
    for n in range(1,14):
        count=sum(covered[p][0] for p in range(n+1))
        labeled=sum((covered[p][1]//comb(13,p))*comb(n,p) for p in range(n+1))
        orders.append([n,count,labeled])
    check([u for _,u,_ in orders]==[1,1,2,3,5,10,24,69,384,5250,232929,28872973,8764098353],
          'unlabeled counts')
    check([l for _,_,l in orders[:10]]==[1,1,2,6,32,353,8390,433039,50166354,13480967630],
          'OEIS A056642 through 10')
    check(orders[-1][-1]==mass,'labeled total')
    def count(t,m):
        return table.get((t,m),[0])[0]
    def middle(t):
        return sum(count(t,m) for m in range(33,55))
    check(middle(8)==902626 and sum(total[:8])+middle(8)==1078588, 'sparse comparison')
    check(sum(count(t,53) for t in range(9))==196991 and count(9,53)==188444 and
          count(10,55)==3165219 and count(10,52)==7757524,'profile comparison')
    check(count(11,53)>0 and count(13,52)>0 and count(12,52)==0, 'last classes')
    check(count(26,26)==2 and sum(count(t,13) for t in range(27))==2,'extremal profiles')
    return dict(total=sum(total),trials=attempts,worst=worst,labeled=mass,flags=flags,
                cells=len(table),layers=total,orders=orders,
                blocks52=[(t,count(t,52)) for t in range(27) if count(t,52)],
                blocks53=[(t,count(t,53)) for t in range(27) if count(t,53)])


def outputs(table,covered,hashes):
    report=audit(table,covered)
    def csv_text(header,rows):
        return ','.join(header)+'\n'+''.join(','.join(map(str,r))+'\n' for r in rows)
    data = {
        'cells.csv':csv_text(COLS,([*k,*v] for k,v in sorted(table.items()))),
        'support.csv':csv_text(['support','designs','labeled'],
                               ([k,*covered[k]] for k in range(14))),
        'shards.sha256':''.join(f'{h}  {name}\n' for h,name in hashes)
    }

    report['sha256']={key:sha256(val.encode('ascii')).hexdigest() for key,val in data.items()}
    data['results.json']=json.dumps(report,indent=2)+'\n'
    return data


def read_hashes(path):
    hashes={}
    for line in path.read_text(encoding='ascii').splitlines():
        h,name=line.split()
        check(name not in hashes and len(h)==64 and all(c in '0123456789abcdef' for c in h),
              'duplicate or invalid digest')
        hashes[name]=h
    check(set(hashes)=={'prefix.txt'}|{f'{i:03d}.txt' for i in range(PARTS)},
          'incomplete checksum list')
    return hashes


def check_tables(ref):
    table={}
    with (ref/'cells.csv').open(newline='',encoding='ascii') as stream:
        reader=csv.reader(stream)
        check(next(reader)==COLS,'cell headers')
        for row in reader:
            t,m,*v=map(int,row)
            check((t,m) not in table and len(v)==6 and 0<=t<=26 and 0<m<=78,'cell')
            table[t,m]=v
    covered={}
    with (ref/'support.csv').open(newline='',encoding='ascii') as stream:
        reader=csv.reader(stream)
        check(next(reader)==['support','designs','labeled'],'support headers')
        for row in reader:
            p,c,w=map(int,row)
            check(p not in covered,'support')
            covered[p]=[c,w]
    hashes=read_hashes(ref/'shards.sha256')
    result=outputs(table,covered,[(h,n) for n,h in hashes.items()])
    for name,s in result.items():
        check((ref/name).read_bytes()==s.encode('ascii'),name)
    return json.loads(result['results.json'])


def compare_replay(ref,out):
    check(digest(out/'roots.txt')==ROOT_DIGEST,'starter file')
    hashes=read_hashes(ref/'shards.sha256')
    data=collect(out/'prefix.txt',out/'shards',hashes)
    for name,s in outputs(*data).items():
        check((ref/name).read_bytes()==s.encode('ascii'),name)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--replay',type=Path,help='also compare the raw outputs of a full rerun')
    args=parser.parse_args()
    ref=Path(__file__).resolve().parent
    summary=check_tables(ref)
    print('Aggregate checks passed.',summary['total'],'designs,',summary['cells'],'cells.')
    if args.replay:
        compare_replay(ref,args.replay)
        print('Every generated file and all recomputed totals match.')
