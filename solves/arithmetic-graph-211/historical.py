"""Rebuild both historical traversals and independently anchor the matching at each search node."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
CASES=[(0,1),(0,2),(0,4),(1,4),(1,5)]

def run(cmd,expected=0,input_text=None):
    p=subprocess.run(cmd,input=input_text,text=True,capture_output=True)
    if p.returncode!=expected:raise RuntimeError((cmd,p.returncode,p.stderr,p.stdout))
    return p

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    with TemporaryDirectory(prefix='arithmetic-211-') as directory:
        scratch=Path(directory);orig=ROOT/'originals'; text=(orig/'search_mrv.cpp').read_text()
        # Preserve both historical traversals. In the extra comparison, choose the cut using
        # all currently occupied vertices. The original traversal freezes cuts before tail packing.
        start=text.index('      for (int i = start; i < end; ++i) {')
        stop=text.index('        int a = w2_order[i]',start)
        patched=text[:start]+'''      int anchor = start;
      for (int pos = start; pos < end; ++pos) {
        if (used[w2_order[pos]]) { anchor = pos; break; }
      }
      for (int step = 0; step < end - start; ++step) {
        int i = start + (anchor - start + step) % (end - start);
'''+text[stop:]
        dynamic=scratch/'dynamic.cpp';dynamic.write_text(patched)
        builds=[('mrv',orig/'search_mrv.cpp'),('descending',orig/'search.cpp'),('dynamic',dynamic),('control',dynamic)]
        for name,source in builds:
            flags=['-DCOLOR_MODULUS=213'] if name=='control' else []
            run(['c++','-std=c++17','-O3',*flags,str(source),'-o',str(scratch/name)])
        def count(job):
            name,g,w=job;seed=3 if name=='descending' else 2
            p=run([scratch/name,str(g),str(w),str(seed)],expected=1)
            match=re.search(r'Core assignments tried: (\d+), valid core completions: (\d+)(?:, tail nodes: (\d+))?',p.stderr)
            assert match and not p.stdout,(name,p)
            return (name,g,w,*[int(m) if m is not None else None for m in match.groups()])
        jobs=[(n,g,w) for n in ['mrv','descending','dynamic'] for g,w in CASES]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:results=list(pool.map(count,jobs))
        for j,(g,w) in enumerate(CASES):
            projected={(row[3],row[4]) for row in results if row[1:3]==(g,w)}
            assert len(projected)==1
            for row in [results[j],results[j+5],results[j+10]]:print(*row)
        control=run([scratch/'control','0','1','2'])
        print(run([sys.executable,'-I','-B',orig/'check_control.py'],input_text=control.stdout).stdout.strip())
        print('Positive control weights below; first column is the prime.')
        print(control.stdout,end='')
        print('PASS: all 15 exact exclusions and the constructive 213-color control.')

if __name__=='__main__':main()
