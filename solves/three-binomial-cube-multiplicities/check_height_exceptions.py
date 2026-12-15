"""Check the eleven eligible exceptions from either height-10,000 residue sieve."""
from ast import literal_eval
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

originals = Path(__file__).resolve().parent / 'originals'
sys.path.insert(0, str(originals / 'eleven'))
from replay import gp, read_sources

common = read_sources('eliminants.gp')
center = common + '\narm(a,b)=vector(4,j,3*a+(j-1)*(b-a));\nW=varhigher("W",Z);\n'
center += (originals / 'five/support.gp').read_text() + (originals / 'five/templates.gp').read_text()
center += read_sources('slices.gp')
width = common + read_sources('quadratic.gp')
exceptions = ('-1', '-2', '-3', '-3/2', '4', '5', '6', '5/2', '4/3', '5/3', '6/5')


def check(ratio):
    for source, name in ((center, 'slice'), (width, 'qslice')):
        output = gp(source + f'\niferr(print({name}({ratio})),e,print(e);quit(1));')
        projection = literal_eval(output.strip())
        if name == 'slice':
            assert len(projection) == 5 and projection[-1] == []
        else:
            assert len(projection) == 4 and projection[-1] == 0
    return ratio + ' excluded by both projections'


with ThreadPoolExecutor(2) as executor:
    for result in executor.map(check, exceptions):
        print(result, flush=True)
