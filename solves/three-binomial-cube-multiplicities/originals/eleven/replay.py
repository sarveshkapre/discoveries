"""Rebuild the global obstruction polynomials and both finiteness certificates."""
import argparse
import concurrent.futures
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from fibers import main as check_fixed_ratios

HERE = Path(__file__).resolve().parent
DUMP = """
dump(H)={
  for(i=0,poldegree(H,x),my(f=polcoef(H,i,x));if(!f,next);
    for(j=0,poldegree(f,y),my(g=polcoef(f,j,y));if(!g,next);
      for(k=0,poldegree(g,r),my(c=polcoef(g,k,r));if(c,print(i," ",j," ",k," ",c)))))
};
"""

def gp(source):
    process = subprocess.run(["gp", "-q", "-f"], input=source+"\nquit\n",
                             capture_output=True, text=True)
    errors = [line for line in process.stderr.splitlines()
              if "***" in line and "Warning:" not in line]
    if process.returncode or errors:
        raise RuntimeError(process.stderr + process.stdout)
    return process.stdout

def quote(path):
    # PARI string literals use backslash escapes.
    return '"' + str(path).replace('\\','\\\\').replace('"','\\"') + '"'

def read_sources(*names):
    return "\n".join((HERE / name).read_text() for name in names)

def make_data(directory):
    directory.mkdir(exist_ok=True, parents=True)
    base = read_sources("eliminants.gp")
    def build(i):
        target = directory / f"H{i}.bin"
        terms = directory / f"H{i}.terms"
        if target.exists() or terms.exists():
            raise ValueError(f"Use a fresh directory for generation: {directory}")
        source = base + DUMP + f'\nH=make({i});writebin({quote(target)},H);dump(H);'
        terms.write_text(gp(source))
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        list(pool.map(build, (2,3,4)))

def rows(path):
    return [tuple(map(int,line.split())) for line in path.read_text().splitlines()]

def verify(directory):
    polys=[]
    for i in (2,3,4):
        terms=rows(directory/f"H{i}.terms")
        coeff={(a,b,r):v for a,b,r,v in terms}
        degree=max(a+b+r for a,b,r in coeff)
        if coeff!={(b,a,r):v for (a,b,r),v in coeff.items()}:
            raise AssertionError(f"isolated-arm symmetry failed in H{i}")
        polys.append(coeff)
        print(f"H{i}: {len(terms)} terms, homogeneous degree {degree}",flush=True)
    exchanged={(a,b,46-a-b-r):v for (a,b,r),v in polys[0].items()}
    if exchanged!=polys[1]:
        raise AssertionError("shared-arm exchange failed")
    check_fixed_ratios(directory/"H2.terms")
    header=read_sources("eliminants.gp","infinity.gp","finite_locus.gp","residue_lift.gp")
    inputs=','.join(f'read({quote(directory/f"H{i}.bin")})' for i in (2,3,4))
    source=header+f'\nH=[{inputs}];\n'
    print(gp(source+'iferr(checkanchor(H,11/7),e,print(e);quit(1));'),flush=True)
    print(gp(source+'iferr(residuecheck(H,10007,13/11),e,print(e);quit(1));'),flush=True)
    controls = read_sources("eliminants.gp","smooth.gp")
    checks = ["check_smooth(193,[76,78,117,98])",
              "check_smooth(227,[58,5,16,53])",
              "check_smooth(263,[84,140,209,261])"]
    print(gp(controls+"\niferr("+";".join(checks)+",e,print(e);quit(1));"),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",type=Path,help="retain generated files in a new or empty directory")
    parser.add_argument("--reuse",type=Path,help="verify an existing set of generated files")
    args=parser.parse_args()
    if args.reuse:
        verify(args.reuse.resolve())
    elif args.save:
        directory=args.save.resolve()
        make_data(directory)
        verify(directory)
    else:
        with TemporaryDirectory() as d:
            make_data(Path(d))
            verify(Path(d))

if __name__=="__main__":
    main()
