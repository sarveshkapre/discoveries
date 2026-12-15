"""Regression checks for a separate verifier built as ./verify, with
the certificate from ./interlace 100 table supplied on standard input."""
from pathlib import Path
import subprocess
import sys

def expect(data, valid):
    test = subprocess.run([Path.cwd()/'verify', '100'], input=data, capture_output=True)
    if test.returncode != (0 if valid else 1):
        raise RuntimeError('unexpected verifier exit')
    if not valid and b'certificate failure' not in test.stderr:
        raise RuntimeError('wrong failure mode')

if __name__ == '__main__':
    data = sys.stdin.buffer.read()
    lines = data.splitlines()
    if len(lines) != 4851:
        raise ValueError('use the complete 100-row table')
    expect(data, True)
    for mismatch in (b'4 1 0 1', b'3 1 1 0', b'3 1 0 1', b'3 1 0 9999999999999999'):
        expect(data.replace(lines[0],mismatch,1), False)
    expect(b'\n'.join(lines[:-1]), False)
    expect(data+b'4 1 0 1\n', False)
    print('Verified the 100-row input and rejected all six altered certificates.')
