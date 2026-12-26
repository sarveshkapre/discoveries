"""Draw the three configurations, with endpoints at vertices of the 84-gon.
Use of floating point is confined to this illustration.
"""
from math import sin,cos,tau,hypot
from pathlib import Path
from grids import HEPTAGONS

W,H=442,146
op=[]
def cmd(z):op.append(z+'\n')
def xy(p):return '%.3f %.3f'%p
def line(pts,style,close=False):
    cmd(style+' '+xy(pts[0])+' m '+' '.join(xy(p)+' l' for p in pts[1:])+(' h B' if close else ' S'))
def dot(p,r,c):
    line([(p[0]+r*cos(tau*i/16),p[1]+r*sin(tau*i/16)) for i in range(16)],c+' rg '+c+' RG 0.06 w',True)
def at(j):
    a=tau*j/84
    return (cx+64*cos(a),73+64*sin(a))

cmd('1 j 1 J')
for ix,u in enumerate(HEPTAGONS):
    cx=(73,221,369)[ix]
    pts=[at(j) for j in range(84)]
    line(pts,'0.972 0.980 0.987 rg 0.53 0.63 0.69 RG 0.55 w',True)
    for a in pts:dot(a,0.54,'0.53 0.63 0.69')
    used=set()
    corners=[]
    for j,i in enumerate(u):
        a,b=(12*j-i)%84,(12*j+i)%84
        used.update((a,b))
        line([pts[a],pts[b]],'0.49 0.62 0.68 RG 0.57 w')
        q,r=tau*j/7,tau*(j+1)/7
        h,g=cos(tau*i/84),cos(tau*u[(j+1)%7]/84)
        x=(h*sin(r)-g*sin(q))/sin(r-q)
        y=(g*cos(q)-h*cos(r))/sin(r-q)
        assert hypot(x,y)<1.00000001
        corners.append((cx+64*x,73+64*y))
    for j in used:dot(pts[j],1.08,'0.19 0.38 0.45')
    line(corners,'0.79 0.916 0.913 rg 0.0 0.33 0.37 RG 1.12 w',True)
    ctr=tuple(sum(l)/7 for l in zip(*corners))
    lens=[hypot(x-ctr[0],y-ctr[1]) for x,y in corners]
    assert max(lens)-min(lens)<1e-10
    dot((cx,73),1.52,'0.09 0.16 0.23')
    dot(ctr,1.86,'0.82 0.29 0.07')
stream=''.join(op).encode()
objects=[b'<< /Type /Catalog /Pages 2 0 R >>',
         b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
         ('<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %d %d] /Resources << >> /Contents 4 0 R >>'%(W,H)).encode(),
         ('<< /Length %d >>\nstream\n'%len(stream)).encode()+stream+b'endstream']
pdf=bytearray(b'%PDF-1.4\n')
offset=[]
for n,o in enumerate(objects,1):
    offset.append(len(pdf))
    pdf+=('%d 0 obj\n'%n).encode()+o+b'\nendobj\n'
k=len(pdf)
pdf+=b'xref\n0 5\n0000000000 65535 f \n'
for j in offset:pdf+=('%010d 00000 n \n'%j).encode()
pdf+=('trailer << /Size 5 /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n'%k).encode()
Path('heptagons.pdf').write_bytes(pdf)
