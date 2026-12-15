"""Replay two exact exclusions on all five-endpoint layouts for spans 66 through 96."""
import csv
import io
import math
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'overlap64'
LOW,HIGH=66,96


def project(tmp):
    exe=tmp/'project'
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',HERE/'project_scan.cpp','-o',exe],check=True)
    out=subprocess.check_output([exe,str(LOW),str(HIGH)],text=True)
    return {int(s):int(n) for s,n in (r.split() for r in out.splitlines())}


def aggregate(tmp):
    # Restrict the original enumeration to the five-vertex graph and extend its storage.
    code=(BASE/'aggregate.cpp').read_text()
    for a,b in [('limit = 64',f'limit = {HIGH}'),('for(int k=3;k<=5;++k)','for(int k=5;k<=5;++k)')]:
        assert code.count(a)==1
        code=code.replace(a,b)
    src=tmp/'aggregate.cpp';src.write_text(code)
    exe=tmp/'aggregate';first=tmp/'pending';last=tmp/'residual'
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',src,'-o',exe],check=True)
    out=subprocess.check_output([exe,str(LOW),str(HIGH),first],text=True)
    rows=list(csv.DictReader(io.StringIO(out),delimiter='\t'))
    counts={int(r['span']):sum(int(v) for k,v in r.items() if k not in ('span','endpoints')) for r in rows}
    remaining=sum(int(r['unresolved']) for r in rows)
    assert all(int(r['endpoints'])==5 for r in rows) and len(first.read_text().splitlines())==remaining
    subprocess.run([sys.executable,'-I',BASE/'aggregate_finish.py',first,last],check=True,stdout=subprocess.PIPE)
    assert last.read_bytes()==b''
    return counts,remaining


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td, ThreadPoolExecutor(2) as pool:
        u=pool.submit(project,Path(td));v=pool.submit(aggregate,Path(td))
        first=u.result();second,pending=v.result()
        assert first==second=={s:30*math.comb(s-1,3) for s in range(LOW,HIGH+1)}
        print(f'PASS both enumerations: {sum(first.values()):,} translated five-endpoint pair layouts at spans {LOW}-{HIGH}.')
        print(f'All {pending:,} aggregate first-pass residuals excluded by shared-coefficient elimination.')
