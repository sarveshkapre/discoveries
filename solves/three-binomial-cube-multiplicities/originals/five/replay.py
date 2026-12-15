"""Check unrestricted collision strata or the nine-term progression templates with PARI."""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess
from flats import strata

HERE = Path(__file__).resolve().parent


def run_gp(source, commands):
    body = '\n'.join('iferr(print('+cmd+'),err,print(err);quit(1));' for cmd in commands)
    result = subprocess.run(['gp','-q','-f'],input=source+'\n'+body+'\nquit(0)\n',
                            capture_output=True,text=True)
    rows = result.stdout.splitlines()
    errors=[line for line in result.stderr.splitlines() if '***' in line and 'Warning:' not in line]
    if result.returncode or errors or len(rows)!=len(commands) or any('error' in v for v in rows):
        raise RuntimeError(result.stderr+'\n'+result.stdout[-2000:])
    return rows


def templates():
    shapes=set()
    for four in combinations(range(9),4):
        v=tuple(i-four[0] for i in four)
        v=tuple(i//gcd(*v) for i in v)
        shapes.add(min(v,tuple(v[-1]-i for i in reversed(v))))
    return sorted(shapes)


def main(mode):
    old = (HERE.parent/'unrestricted'/'path.gp').read_text()
    helpers = old[old.index('project_on_line('):old.index('value(f,a,b)')]
    base = (HERE/'nodes.gp').read_text().replace('nine(r,a,b)={',helpers+'\nnine(r,a,b)={')
    records = strata()
    assert Counter((n,d) for n,d,_,_ in records)=={(9,1):230,(10,2):28}
    if mode=='nine':
        cmds=['nine('+','.join(p)+')' for n,d,p,k in records if n==9]
        assert run_gp(base,cmds)==['[]']*230
        print('PASS aggregate nine-node constraints on 230 collision lines, no rational candidate.')
    elif mode=='templates':
        import ast
        shapes=templates()
        cmds=['coverage(['+','.join(map(str,v))+',x])' for v in shapes]
        output=run_gp(base+(HERE/'templates.gp').read_text(),cmds+['large_template()'])
        result=[ast.literal_eval(row) for row in output[:-1]]
        assert int(output[-1])==955049953
        worst=[max(w[j] for _,w in result) for j in range(2)]
        assert len(shapes)==31 and sum(n for n,_ in result)==712 and worst==[0,0]
        print(f'PASS {len(shapes)} primitive four-point templates, {len(shapes)*30} layouts, '
              f'{sum(n for n,_ in result)} with eleven generic nodes, maximum residual spans {worst}.')
        print('PASS large family with M=955049953 and an arbitrary rational fifth exponent, both eliminations.')
    else:
        route=int(mode=='pivots')
        representatives={}
        for n,d,params,key in records:
            if n==10:
                representatives.setdefault(key,params)
        assert len(representatives)==9
        for key,params in representatives.items():
            cmd='ten('+','.join(params)+f',{route})'
            assert run_gp(base,[cmd])==['[]'],key
            print(f'PASS {mode} chart for {key}',flush=True)
        print(f'PASS {mode}: all 28 planes via their nine symmetry classes, no rational candidate.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['nine','derivative','pivots','templates'])
    main(parser.parse_args().mode)
