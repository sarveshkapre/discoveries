"""Recompile the archived graph enumerators and check the games on the saved candidates."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import os
import re
import subprocess
import tempfile

BASE=Path(__file__).resolve().parent
SRC=BASE/'originals'/'historical'
def hollom_control():
    edges=[(0,1),(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,6),(2,5),(2,6),(3,4),(3,5),(5,6)]
    adj=[{w for v,w in edges if v==u}|{v for v,w in edges if w==u} for u in range(7)]
    assert all(v in adj[u] for u,v in combinations([0,1,3,5],2))
    def wins(k,connected):
        @cache
        def win(state):
            colored={i for i,c in enumerate(state) if c}
            if len(colored)==7:return True
            alice=len(colored)%2==0
            has_move=False
            for u in set(range(7))-colored:
                if connected and colored and not (adj[u]&colored):continue
                taken={state[v] for v in adj[u]}
                for c in range(1,k+1):
                    if c in taken:continue
                    has_move=True
                    if win(state[:u]+(c,)+state[u+1:])==alice:return alice
            return has_move and not alice
        return win((0,)*7)
    values=[(k,wins(k,False),wins(k,True)) for k in range(1,6)]
    print('Independent seven-vertex control',values,flush=True)
    assert next(k for k,o,c in values if o)==4 and next(k for k,o,c in values if c)==5

def main():
    hollom_control()
    with tempfile.TemporaryDirectory(prefix='color-games-') as t:
        tmp=Path(t)
        def build(name,src):
            out=tmp/name
            subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3',str(src),'-o',out],check=True)
            return out
        def replay(name):
            exe=build(name,SRC/(name+'.cpp'))
            lines=subprocess.check_output([exe],text=True)
            print(lines,flush=True)
            return lines
        roots=replay('rooted')
        pairs={tuple(map(int,m.groups()[:2])):int(m[5]) for m in
               re.finditer(r'^(\d+) (\d+) : (-?\d+) (-?\d+) (-?\d+)$',roots,re.M)}
        assert set(pairs)==set(combinations(range(7),2))|{(v,v) for v in range(7)}
        assert set(pairs.values())=={1}
        coronas=replay('corona')
        assert len(re.findall('^P[23] corona',coronas,re.M))==11
        candidates=set()
        for f in sorted(SRC.glob('candidates.txt')):
            for line in f.read_text().splitlines():
                m=re.fullmatch(r'(\d+) :(.*)',line)
                if m:
                    n=int(m[1]);edges=tuple(sorted(tuple(map(int,e.split('-'))) for e in m[2].split()))
                    assert len(set(edges))==len(edges) and all(0<=u<v<n for u,v in edges)
                    candidates.add((n,edges))
        eval_code=(SRC/'rooted.cpp').read_text().split('int main() {')[0]+"""
int main() {
  int n, m;
  while (std::cin >> n >> m) {
    Graph g{n};
    for(int i=0; i<m; ++i){int u,v; std::cin>>u>>v; g.toggle(u,v);}
    if(!g.is_connected()) return 2;
    for(int k=1; k<=7; ++k)
      std::cout << solve(g,false,k,1000000) << " " << solve(g,true,k,1000000) << " ";
    std::cout << std::endl;
  }
}
"""
        source=tmp/'evaluate.cpp'
        source.write_text(eval_code)
        exe=build('evaluate',source)
        graphs=sorted(candidates)
        inputs=''.join(' '.join(map(str,[n,len(edges),*(x for edge in edges for x in edge)]))+'\n' for n,edges in graphs)
        outcomes=subprocess.check_output([exe],input=inputs,text=True).splitlines()
        assert len(graphs)==len(outcomes)
        pair_counts=Counter()
        for (n,edges),row in zip(graphs,outcomes):
            values=list(map(int,row.split()))
            def minimum(values):
                for k,w in enumerate(values,1):
                    if w<0:return None
                    if w:return k
            ordinary=minimum(values[::2]);connected=minimum(values[1::2])
            pair_counts[ordinary,connected]+=1
        print('Logged graph candidates',len(graphs),'on orders',sorted({g[0] for g in graphs}),flush=True)
        for (a,b),ct in pair_counts.items():
            print('ordinary',a,'connected',b,'graphs',ct)
        assert sum(pair_counts.values())==50 and all(b-a<2 for a,b in pair_counts)
if not __debug__:raise RuntimeError('enable assertions')
if __name__=='__main__':
    main()
