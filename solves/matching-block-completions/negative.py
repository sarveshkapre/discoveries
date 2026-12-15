from pathlib import Path
import subprocess
witness=Path("exceptions.txt").read_text().splitlines()[-1].split()
tests=[("out-of-range index",4,"23","invalid opcode or wire"),
       ("operation",3,"2","invalid opcode or wire"),
       ("truncated",len(witness)-1,"","missing gate"),
       ("orientation",1,"128","size or orientation")]
def run(tokens,expected):
    proc=subprocess.run(["./truth","/dev/stdin"],input=" ".join(tokens)+"\n",text=True,capture_output=True)
    if expected is None:
        assert proc.returncode==0 and len(proc.stdout.splitlines())==1
    else:
        assert proc.returncode==2 and expected in proc.stderr and not proc.stdout,proc
run(witness,None)
for key,off,val,reason in tests:
    x=witness.copy()
    x[off]=val
    run(x,reason)
run(witness[:-3]+["0","0","0"],"gate mismatch")
print("Valid circuit accepted. Invalid wire, opcode, length, orientation and wrong output rejected.")
