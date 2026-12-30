"""Two views of the same normalized residual. Requires reportlab 4."""
from pathlib import Path
from decimal import localcontext
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from figure_fonts import install, set_label
install()
from quet_waves import errors, direct

root=Path(__file__).resolve().parents[1]
ink='#1C3544'
ocean='#12566A'
brick='#9A411D'
faint='#D9E1E5'
paper='#FFFFFF'
c=canvas.Canvas(str(root/'papers'/'two-scales.pdf'),pagesize=(426,245),invariant=1,initialFontName='Vera')
c.setTitle('The normalized remainder inside blocks and at block starts')


def label(x,y,t,align='left',color=ink,bold=False,size=9):
    set_label(c,x,y,t,align,bold,size)
    c.setFillColor(HexColor(color))
    {'left':c.drawString,'right':c.drawRightString,'mid':c.drawCentredString}[align](x,y,t)


def line(x,y,u,v,color=ink,thick=.5):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(thick)
    c.line(x,y,u,v)


a=direct(1014914)
assert [a[i] for i in range(1346,1350)]==[883394,884740,886086,887432]
assert [a[i] for i in range(54,58)]==[1298,1346,1394,1442]


def panel(bottom,first,last,ticks,hi,lo,axis,title,index,marks,offset=0):
    X=lambda t:34+(t-first)*369/(last-first)
    Y=lambda t:bottom+77*(t-lo)/(hi-lo)
    for y in axis:
        label(27,Y(y)-3,'0' if y==0 else f'{y:.1f}','right',size=8.5)
        line(34,Y(y),403,Y(y),ink if y==0 else faint)
    for t in ticks:
        line(X(t),bottom-1,X(t),bottom+77,faint)
        label(X(t),bottom-12,f'{t-offset:,}','mid')
    label(34,bottom+86,title[0],bold=True,size=10)
    label(403,bottom+86,title[1],'right',size=9)
    pts=[]
    path=c.beginPath()
    for t in range(first,last+1):
        n=index(t)
        e=float(errors(n,a[n])[-1])
        assert lo<=e<=hi
        if t==first:
            path.moveTo(X(t),Y(e))
        else:
            path.lineTo(X(t),Y(e))
        if t in marks:
            pts.append((X(t),Y(e)))
    c.setStrokeColor(HexColor(ocean))
    c.setLineWidth(1.18)
    c.drawPath(path)
    for x,y in pts:
        c.setFillColor(HexColor(brick))
        c.setStrokeColor(HexColor(paper))
        c.setLineWidth(.55)
        c.circle(x,y,2.45,fill=1,stroke=1)


with localcontext() as ctx:
    ctx.prec=48
    ticks=a[1346:1350]
    panel(143,ticks[0],ticks[-1],ticks,.08,-.27,[-.2,-.1,0],
          ('Three consecutive blocks','Index n minus 883,394'),
          lambda t:t,set(ticks),ticks[0])
    ticks=a[54:58]
    panel(21,ticks[0],ticks[-1],ticks,.36,-.06,[0,.1,.2,.3],
          ('Only the left endpoints','Block number p'),
          lambda t:a[t],set(range(1346,1350)))
c.save()
