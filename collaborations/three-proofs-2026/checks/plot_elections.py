"""Make the integer-data plot, reportlab 4. Run beside elections.py."""
from pathlib import Path
from math import sqrt, ceil
import runpy
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from figure_fonts import install, set_label
install()
root=Path(__file__).resolve().parents[1]
fixed=runpy.run_path(str(root/'checks'/'elections.py'))['fixed']
ink='#1C3544'
ocean='#12566A'
brick='#9A411D'
faint='#DFE5E9'
c=canvas.Canvas(str(root/'papers'/'votes-curve.pdf'),pagesize=(426,144),invariant=1,initialFontName='Vera')
c.setTitle('Excess above the balanced-election envelope')
def label(x,y,t,align='left',color=ink,bold=False,size=9):
    set_label(c,x,y,t,align,bold,size)
    c.setFillColor(HexColor(color))
    {'left':c.drawString,'right':c.drawRightString,'mid':c.drawCentredString}[align](x,y,t)
def line(x,y,u,v,color=ink,thick=.5):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(thick)
    c.line(x,y,u,v)
left,right=160,400
points=[]
for n in range(left,right+1):
    votes=min(fixed(n,k) for k in range(1,n+1))
    t=4*votes-n-1
    points.append((n,t-sqrt(2*n+1)))
m=ceil(max(y for n,y in points)/4)*4
X=lambda n:23+(n-left)*388/(right-left)
Y=lambda t:22+t*96/m
for i in range(0,m+1,4):
    label(16,Y(i)-3,str(i),'right')
    line(X(left),Y(i),X(right),Y(i),faint if i else ink)
for i in (160,220,300,340,400):
    line(X(i),21,X(i),18)
    label(X(i),6,str(i),'mid')
label(23,133,'Excess over the lower bound',bold=True)
label(411,133,'Number of voters','right',size=8.5)
for (a,b),(u,v) in zip(points,points[1:]):
    line(X(a),Y(b),X(u),Y(v),ocean,.78)
for n,y in points:
    x=X(n)
    if y==0:
        c.setFillColor(HexColor(brick))
        c.circle(x,Y(y),2.25,fill=1,stroke=0)
        label(x,6,str(n),'mid',color=brick,bold=True,size=9)
    if n==342:
        c.setFillColor(HexColor(brick))
        c.rect(x-2,Y(y)-2,4,4,fill=1,stroke=0)
        line(x,Y(y)+2,x+8,Y(y)+9,brick,.6)
        label(x+10,Y(y)+8,'342',color=brick,bold=True,size=8)
c.save()
