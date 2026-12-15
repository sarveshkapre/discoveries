"""Fault-injection tests for the census records."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from audit42 import parse, check_tables


def refuse(call,*args):
    try:
        call(*args)
    except (ValueError,IndexError):
        return 1
    raise ArithmeticError('accepted malformed data')


def main():
    start=['SETTINGS 0 512 2277','row 9 60 1 2 2 6227020800 56043187200 0']
    support=[f'support {p} 0 0' for p in range(13)]+['support 13 1 6227020800','done']
    raw='\n'.join(start+support)
    parse(raw,0)
    n=refuse(parse,raw,1)
    for damage in [raw[:-3],raw.replace('2277','2278'),raw.replace('row 9','row 8'),
                   raw.replace('9 60','9 61'),raw.replace('1 2 2','1 1 2'),
                   raw.replace('56043187200','56043187201'),raw.replace('row','unknown'),
                   raw.replace('support 13 1','support 13 0'),
                   raw.replace('support 11','support 10'),
                   '\n'.join(start+[start[1]]+support)]:
        n+=refuse(parse,damage,0)
    check_tables(HERE)
    with TemporaryDirectory() as temp:
        ref=Path(temp)
        files=['cells.csv','support.csv','results.json','shards.sha256']
        for f in files:
            (ref/f).write_bytes((HERE/f).read_bytes())
        def reject(f,data):
            (ref/f).write_bytes(data)
            failed=refuse(check_tables,ref)
            (ref/f).write_bytes((HERE/f).read_bytes())
            return failed
        table=(ref/'cells.csv').read_bytes().splitlines(keepends=True)
        n+=reject('cells.csv',b''.join(table[:-1]))
        n+=reject('cells.csv',b''.join(table+table[-1:]))
        for j in range(2,8):
            row=table[-1].strip().split(b',')
            row[j]=str(int(row[j])+1).encode()
            n+=reject('cells.csv',b''.join(table[:-1])+b','.join(row)+b'\n')
        n+=reject('support.csv',b'\n'.join((ref/'support.csv').read_bytes().splitlines()[:-1])+b'\n')
        n+=reject('results.json',b'{}\n')
        sha=(ref/'shards.sha256').read_bytes()
        n+=reject('shards.sha256',(b'b' if sha.startswith(b'a') else b'a')+sha[1:])
        n+=reject('shards.sha256',b'Z'+sha[1:])
        n+=reject('shards.sha256',sha+sha.splitlines(keepends=True)[0])
        n+=reject('shards.sha256',sha.split(b'\n',1)[1])
        check_tables(ref)
    print('Rejected',n,'malformed outputs or tables.')


if __name__=='__main__':
    main()
