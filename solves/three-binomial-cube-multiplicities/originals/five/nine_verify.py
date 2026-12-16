"""Second chart for nine expanded powers. Fix the disjoint pair at (0,1)."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ZERO = (0, 0, 0, 0)
ONE = (0, 0, 0, 1)
E = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), ZERO, ONE]
PAIRS = ((0,1), (0,2), (3,4))


def cross(u,v):
    return tuple(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3))


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def collision_lines():
    nodes = {tuple((3-j)*u+j*v for u,v in zip(E[a],E[b])) for a,b in PAIRS for j in range(4)}
    planes = {tuple(a-b for a,b in zip(u,v)) for u,v in combinations(nodes,2)}
    lines = set()
    for p,q in combinations(planes,2):
        direction = cross(p[:3],q[:3])
        if not any(direction):
            continue
        k = next(k for k,v in enumerate(direction) if v)
        h,i = (k+1)%3,(k+2)%3
        origin = [F(0)]*3
        origin[h] = F(q[3]*p[i]-p[3]*q[i],direction[k])
        origin[i] = F(p[3]*q[h]-q[3]*p[h],direction[k])
        delta = tuple(F(v,direction[k]) for v in direction)
        assert dot(p[:3],origin)+p[3]==dot(q[:3],origin)+q[3]==0
        def restrict(v):
            return dot(v[:3],origin)+v[3],dot(v[:3],delta)
        if len(set(map(restrict,E)))==5 and len(set(map(restrict,nodes)))==9:
            lines.add(tuple(map(restrict,E)))
    return sorted(lines)


def run():
    prior = (HERE.parent/'unrestricted'/'path.gp').read_text()
    test = prior[prior.index('project_on_line('):prior.index('\\\\ Route 2:')]
    lines=collision_lines()
    code = ['default(parisize,96000000);','Z=varhigher("Z",x);',test,
            'arm(a,b)=vector(4,j,(4-j)*a+(j-1)*b);',
            'canon(f)={my(c=subst(f,x,0),d=subst(f,x,1)-c);if(d,d*x+c,c)};',
            'run(p)={my(arms=apply(v->apply(canon,v),[arm(p[1],p[2]),arm(p[1],p[3]),arm(0,1)]),g=project_all(arms));if(!g,error("no projected obstruction",p));my(roots=Vec(nfroots(,g)),bound=0);for(i=1,#roots,my(v=apply(f->subst(f,x,roots[i]),p));if(#Set(v)==5 && #Set(concat(apply(w->apply(f->subst(f,x,roots[i]),w),arms)))==9,bound=max(bound,lcm(apply(denominator,v))*(vecmax(v)-vecmin(v)))));bound};']
    for pts in lines:
        v=','.join(f'({a})+({b})*x' if b else str(a) for a,b in pts)
        code.append(f'iferr(print(run([{v}])),err,print(err);quit(1));')
    out=subprocess.run(['gp','-q','-f'],input='\n'.join(code)+'\nquit(0)\n',capture_output=True,text=True,check=True)
    bounds=list(map(int,out.stdout.splitlines()))
    assert len(bounds)==len(lines)==230 and max(bounds)<=96
    print(f'PASS independent remote-pair chart, {len(lines)} lines with nine nodes, maximum candidate normalized span {max(bounds)} (0 means none).')


if __name__=='__main__':
    run()
