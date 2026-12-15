"""Replay the 13-point census. Supply a binary compiled from design.cpp."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from audit42 import (check, digest, parse, compare_replay, read_hashes,
                     SOURCE_DIGEST, ROOT_DIGEST, PARTS)


def replay(binary,out,jobs,parts,resume):
    check(digest(HERE/'design.cpp')==SOURCE_DIGEST,'wrong source')
    binary=binary.resolve(strict=True)
    check(binary.is_file() and os.access(binary,os.X_OK),'binary path')
    hashes=read_hashes(HERE/'shards.sha256')
    check(jobs>0 and all(0<=j<PARTS for j in parts) and len(parts)==len(set(parts)),
          'invalid jobs or shards')
    if not resume:
        out.mkdir()
    check(out.is_dir() and not out.is_symlink(),'output directory')
    out=out.resolve()
    shards=out/'shards'
    check(not shards.is_symlink(),'shards directory')
    shards.mkdir(exist_ok=resume)
    roots=out/'roots.txt'
    prefix=out/'prefix.txt'
    env={'HOME':str(out),'PATH':'/usr/bin:/bin','TMPDIR':str(out)}

    def verify(path,part):
        check(not path.is_symlink() and path.is_file(),'missing or linked file')
        check(digest(path)==hashes[path.name],path.name+' digest')
        parse(path.read_text(encoding='ascii'),part)

    def publish(source,dest):
        # The link is atomic and fails if another run created dest.
        os.link(source,dest)

    if roots.exists() and prefix.exists() and resume:
        check(not roots.is_symlink() and digest(roots)==ROOT_DIGEST,'starter file')
        verify(prefix,None)
    else:
        with TemporaryDirectory(dir=out) as tmp:
            f,g=Path(tmp)/roots.name,Path(tmp)/prefix.name
            with f.open('xb') as stream,g.open('xb') as log:
                subprocess.run([binary,'start'],check=True,cwd=out,env=env,
                               stdin=subprocess.DEVNULL,stdout=stream,stderr=log)
            check(digest(f)==ROOT_DIGEST,'starter file')
            verify(g,None)
            for src,dst in ((f,roots),(g,prefix)):
                if resume and dst.exists():
                    check(not dst.is_symlink() and digest(dst)==digest(src),dst.name)
                else:
                    publish(src,dst)
    print('Starter list and prefix match.',flush=True)

    def run(i):
        dest=shards/f'{i:03d}.txt'
        if resume and dest.exists():
            verify(dest,i)
            return i
        with TemporaryDirectory(dir=shards) as tmp:
            new=Path(tmp)/dest.name
            with roots.open('rb') as inp,new.open('xb') as stream:
                subprocess.run([binary,'extend',str(i),str(PARTS)],check=True,
                               cwd=out,env=env,stdin=inp,stdout=stream)
            verify(new,i)
            publish(new,dest)
        return i

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures=[pool.submit(run,i) for i in parts]
        try:
            for count,f in enumerate(as_completed(futures),1):
                print(f'{count}/{len(parts)}  shard {f.result()} matches.',flush=True)
        except BaseException:
            for f in futures:
                f.cancel()
            raise
    if len(parts)==PARTS:
        compare_replay(HERE,out)
        print('Full replay verified including all tables and the extension counts.')
    else:
        print('Partial replay only. Resume without --shard for a complete comparison.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    parser.add_argument('out',type=Path,help='new output directory, local filesystem')
    parser.add_argument('--jobs',type=int,default=1,help='concurrent workers after the prefix')
    parser.add_argument('--resume',action='store_true',help='check existing files and compute missing ones')
    parser.add_argument('--shard',action='append',type=int,help='only this part, repeatable, 0 to 511')
    a=parser.parse_args()
    replay(a.binary,a.out,a.jobs,a.shard if a.shard else range(PARTS),a.resume)
