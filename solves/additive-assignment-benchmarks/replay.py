"""Recheck the finite tables in a temporary build directory using Python 3.10+ and C++17."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent

def compact(key,z):
    if key=='incidence':
        return dict(ranks=[[r[x] for x in ['n','k','rank_mod2','lis_tail','columns']] for r in z['tests']],
                    scores={k:[r['correct'],r['total']] for k,r in z['ceilings'].items()})
    if key=='sparse':
        return dict(sizes={k:[v['trials'],v['cycle_lengths']] for k,v in z['ordinary'].items()},
                    five=z['five_full'],seven={k:v['complete'] for k,v in z['seven'].items()},profiles=z['exclusions'])
    if key=='two_token':
        return [[r[k] for k in ('labels','scale','count','first_hits','exact_name_winner_hits')]
                +[round(r['mean_correct_absolute'],10)] for r in z]
    if key=='binary':
        return {k:z[k] for k in ('histograms','total','optimum','optimizers','parity_bits','sizes')}
    return z

def replay():
    expected=json.loads((HERE/'checks.json').read_text())
    def check(k,r):
        if expected.pop(k)!=r:
            raise ValueError('Reproduction mismatch for '+k)
        print('verified',k,flush=True)
    with TemporaryDirectory() as tmp:
        for name in ['orders','seven','triangles','binary']:
            exe=Path(tmp)/name
            subprocess.run(['c++','-O3','-std=c++17',str(HERE/(name+'.cpp')),'-o',str(exe)],cwd=tmp,check=True)
            if name in ('orders','seven'):
                subprocess.run([str(exe),'results.csv'],cwd=tmp,stdout=subprocess.PIPE,check=True)
                check(name,(Path(tmp)/'results.csv').read_text().splitlines())
            elif name=='triangles':
                cap=list(map(int,subprocess.check_output([str(exe)],cwd=tmp).split()))
                check(name,cap)
            else:
                bits=subprocess.check_output([str(exe)],cwd=tmp)
    for k in ['incidence','prices','information','binary','latin','panels','sparse','two_token']:
        raw=subprocess.check_output([sys.executable,'-BEsS',k+'.py'],input=bits if k=='binary' else b'',cwd=HERE)
        check(k,compact(k,json.loads(raw)))
    if expected:raise ValueError('Missing tests')

if __name__=='__main__':replay()
