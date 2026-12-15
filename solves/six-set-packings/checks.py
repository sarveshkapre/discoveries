"""Reproduce computational checks, using separately supplied data with pinned hashes."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import lcm
from pathlib import Path
import gzip
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE
sys.path.insert(0, str(SRC))
PINS = {
    'a58.10.6.99H': '62c7fede0b875832a5c11c995efc1e2481c842b61aecd9bea9000fc85b992fae',
    'a59.10.6.100H': '7fefeb6280e9b1589341ca3e575b7ab56ab813a1794067be99e46ad405c6a6bd',
    '2-45-5-1.des.gz': '2881f310c46f4d605921fcbbe62d5be7677367744d468cc0c6a79615c67ddef5',
}

def run(cmd, *, output=None):
    print('Run', ' '.join(Path(str(x)).name for x in cmd), flush=True)
    subprocess.run(list(map(str, cmd)), check=True, stdout=output,
                   env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1', 'PYTHONUNBUFFERED': '1'})

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['codes','exchanges','coordinates','steiner','symmetry','plane','phases','heuristics'])
    parser.add_argument('data',type=Path,help='directory holding the three original data files')
    parser.add_argument('scratch',type=Path,help='writable directory for intermediate files')
    args = parser.parse_args()
    data = args.data.resolve()
    tmp = args.scratch.resolve()/args.mode
    tmp.mkdir(parents=True,exist_ok=True)
    for name, expected in PINS.items():
        if sha256((data/name).read_bytes()).hexdigest() != expected:
            raise ValueError(f'Unexpected input {name}')
    seed58,seed59,designs=[data/name for name in PINS]
    def py(file,*args):
        run([sys.executable,'-B',SRC/(file+'.py'),*args])
    def binary(name):
        path=tmp/name
        run(['c++','-O3','-std=c++20',SRC/(name+'.cpp'),'-o',path])
        return path
    if args.mode=='codes':
        for n,size,seed in [(58,99,seed58),(59,100,seed59)]:
            header,*rows=seed.read_text().split()
            words=[int(x,16) for x in rows]
            assert header=='$BASE=16' and len(set(words))==len(words)==size
            assert all(x.bit_count()==6 and 0<x<2**n for x in words)
            assert min((x^y).bit_count() for x,y in combinations(words,2))==10
            print(n, size,'checked pairs',size*(size-1)//2)
            if n==59:
                text=(SRC/'PackingWitness.lean').read_text().split('private def data')[1].split('private def row')[0]
                sets=re.findall(r'\{([0-9]+(?:,\s*[0-9]+){5})\}',text)
                lean_words=[sum(1<<int(i) for i in row.split(',')) for row in sets]
                assert len(lean_words)==size and set(lean_words)==set(words)
                print('All 100 Lean blocks match the original hex data.')
        for file,size,excess in [('pg11-58-best.txt',93,0),('seed58-repair-best.txt',100,9)]:
            header,*words=(HERE/file).read_text().split()
            masks=[int(w,16) for w in words]
            assert header=='$BASE=16' and len(set(masks))==len(masks)==size
            assert all(0<w<2**58 and w.bit_count()==6 for w in masks)
            pairs=Counter(pair for w in masks for pair in combinations([i for i in range(58) if w>>i&1],2))
            assert sum(v-1 for v in pairs.values())==excess
            print(file,'distinct blocks',size,'excess pair uses',excess)
    if args.mode=='exchanges':
        candidates=tmp/'neighbors.txt'
        with candidates.open('w') as out:
            run([binary('neighbors'),58,6,seed58],output=out)
        run([binary('verify_neighbors'),seed58,candidates])
        py('exchanges',candidates,99,6)
    if args.mode=='coordinates':
        py('shorten',seed59)
        py('point_exchanges',seed58)
    if args.mode=='steiner':
        py('steiner_data',designs,tmp/'designs.txt')
        run([binary('steiner_obstruction'),tmp/'designs.txt'])
        py('verify_steiner_obstruction',designs)
    if args.mode=='plane':
        run([binary('plane_homology'),tmp/'plane-'])
    if args.mode=='symmetry':
        from seed_symmetry import cycle_type,load,maps
        words=load(seed58)
        group=list(maps(58,words,words))
        orders=Counter(lcm(*cycle_type(p)) for p in group)
        elements=[p for p in group if lcm(*cycle_type(p))==6]
        assert len(group)==72 and len(elements)==6
        perm=tmp/'permutation.txt'
        py('seed_symmetry',seed58,perm)
        assert tuple(map(int,perm.read_text().split()))==min(elements)
        print('group element orders',sorted(orders.items()),flush=True)
        orbit_file=tmp/'orbits.txt'
        run([binary('seed_orbits'),perm,seed58,8,orbit_file])
        with orbit_file.open() as file:
            weights=list(map(int,next(file).split()))
            for row in file:
                assert int(row.split()[1],16)>0
        assert sorted(weights)==[1]*2+[2]*2+[3]*3+[6]*14
        search=binary('orbit_exchanges')
        # Search for additions beyond the retained seed, then for all equal-size replacements.
        for delta,expected,label in [(1,0,'increase'),(0,23,'equal')]:
            result=tmp/(label+'.txt')
            run([search,orbit_file,1,8,delta,1000,result])
            rows=result.read_text().splitlines()
            assert len(set(rows))==len(rows)==expected
            if rows:
                py('seed_symmetry',seed58,perm,'--exchanges',result)
    if args.mode=='heuristics':
        run([binary('search'),58,seed58,64321,250000,tmp/'new-58.txt'])
        run([binary('fivefold'),10558,250000,2,tmp/'fivefold.txt'])
        output=tmp/'plane-93.txt'
        run([binary('projective_search'),5811,400000,output])
        published=(HERE/'pg11-58-best.txt').read_text().split()
        assert set(output.read_text().split())==set(published)
    if args.mode=='phases':
        samples = HERE
        for file,digest in json.loads((samples/'hashes.json').read_text()).items():
            if not re.fullmatch(r'[a-zA-Z0-9-]+[.]txt', file):
                raise ValueError('invalid filename')
            with gzip.open(samples/(file+'.gz'),'rb') as f:
                unpacked = f.read(32000001)
            if len(unpacked)>32000000:
                raise ValueError('oversized sample')
            assert sha256(unpacked).hexdigest()==digest
            (tmp/file).write_bytes(unpacked)
        signs_program = binary('sixfold_signs')
        for tag,files,sizes in [
            ('small',['sixfold-skeletons.txt','profile-factors57.txt','signs57-all.txt'],[32,330,616]),
            ('large',['skeletons57-batch.txt','factors57-batch.txt','signs57-batch.txt'],[768,4919,7064])]:
            paths=[tmp/f for f in files]
            assert [len(p.read_text().splitlines()) for p in paths]==sizes
            py('sixfold_grams',paths[0],tmp/(tag+'-grams.txt'),tmp/(tag+'-char.txt'))
            signed=tmp/(tag+'-regenerated.txt')
            run([signs_program,paths[1],tmp/(tag+'-char.txt'),sizes[1],100000,5000,signed])
            assert sorted(signed.read_bytes().splitlines())==sorted(paths[2].read_bytes().splitlines())
            py('sixfold_residues',*paths,tmp/(tag+'-witness.txt'))
            if tag=='small':
                py('sixfold_lift',*paths[:2],tmp/'lift-witness.txt','--signs',paths[2],'--limit',2000000)
        py('verify_sixfold_residues')

if __name__=='__main__':
    main()
