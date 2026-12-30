"""Original vector figures for the square-list paper. Run with reportlab 4."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from figure_fonts import install, set_label
install()
root=Path(__file__).resolve().parents[1]/'papers'
ink='#193340'
ocean='#145365'
brick='#8E421E'
gray='#DEE6E9'
sky='#91B9BF'
def start(name,title,w,h):
    global c
    c=canvas.Canvas(str(root/name),pagesize=(w,h),invariant=1,initialFontName='Vera')
    c.setTitle(title)
def label(x,y,t,align='left',color=ink,bold=False,size=9):
    set_label(c,x,y,t,align,bold,size)
    c.setFillColor(HexColor(color))
    {'left':c.drawString,'right':c.drawRightString,'mid':c.drawCentredString}[align](x,y,t)
def line(x,y,u,v,color=ink,thick=.5):
    c.setStrokeColor(HexColor(color)); c.setLineWidth(thick); c.line(x,y,u,v)
def box(x,y,s,fill,border=ink,width=.5):
    c.setStrokeColor(HexColor(border)); c.setLineWidth(width)
    c.setFillColor(HexColor(fill)); c.rect(x,y,s,s,stroke=1,fill=1)
start('pairs.pdf','Side sums at excess deficit eight',426,145)
for pos,(n,a,b,tail) in enumerate(((32,16,16,[3]),(32,17,15,[2,2]),(32,18,14,[]),(33,17,16,[3]))):
    x=[3,106,209,333][pos]; y=24; unit=88/n
    box(x,y,88,'#FFFFFF')
    assert a+b==n and a*a+b*b-2+sum(s*s-1 for s in tail)==(n*n+1)//2-2+8
    for startx,side,clr in [(0,a,ocean),(a,b,sky)]:
        box(x+startx*unit,y,unit*side,clr)
        label(x+(startx+side/2)*unit,y+side*unit/2-3,str(side),'mid',
              '#FFFFFF' if not startx else ink,True,10)
    for i,t in enumerate(tail):
        box(x+i*t*unit,y+a*unit,t*unit,brick)
    name={0:'No other sides',1:'One 3',2:'Two 2s'}[len(tail)]
    label(x+44,7,name,'mid')
label(3,129,'Side 32',bold=True,size=10)
label(297,129,'Three lists','right')
label(333,129,'Side 33',bold=True,size=10)
label(421,129,'One list','right')
line(3,122,297,122);line(333,122,421,122)
c.save()

start('shelves.pdf','Charging the next head in a failed shelf placement',426,177)
x=26; y=15; u=9
box(x,y,17*u,'#FFFFFF')
cursor=y+17*u
for i,row in enumerate([[8,6],[5,5,4],[4,4,4,4]]):
    cursor-=u*row[0]
    left=x
    for j,t in enumerate(row):
        box(left,cursor,t*u,ocean if not j else gray)
        label(left+t*u/2,cursor+t*u/2-3, str(t),'mid','#FFFFFF' if not j else ink,True,10)
        left+=t*u
    c.setDash(2,2);line(left,cursor+row[0]*u/2,x+17*u,cursor+row[0]*u/2,brick,.8);c.setDash()
    label(x+17*u+8,cursor+row[0]*u/2-3, str(17-sum(row))+' left',color=brick,size=9)
label(x+76.5,2,'Width 17','mid')
label(238,153,'The first unused square',bold=True,size=10)
label(238,136,'A side of 5 cannot follow 8 and 6.')
label(238,122,'Their sum would be 19.')
label(238,98,'Charge to the next head',bold=True,size=10)
label(238,81,'The 6 and the first 5 have width 11.')
label(238,67,'The required width is 18 minus 8.')
label(238,43,'Why the shelf run stops',bold=True,size=10)
label(238,26,'The heads use all 17 units of height.')
label(238,12,'A further 3 starts a fourth shelf.')
c.save()

from squares import shelves, turned, check_grid
start('turn.pdf','A side-419 board with and without the turn',426,225)
w=419
sides=(180,120,120,100,100,100)+(20,)*16
assert shelves(w,sides) is None
left=shelves(w,sides[:-1])
right=turned(w,sides)
check_grid(w,sides[:-1],left)
check_grid(w,sides,right)
S=175
k=S/w
for idx,layout in enumerate([left,right]):
    X=14+idx*223
    Y=28
    box(X,Y,S,'#FFFFFF')
    label(X+S/2,Y+S+9,'Horizontal shelves' if not idx else 'Turn after the first shelf','mid',bold=True,size=10)
    for i,(x,y,t) in enumerate(layout):
        col=ocean if i in [0,2,5 if not idx else 4] else (sky if t>20 else gray)
        box(X+x*k,Y+S-(y+t)*k,t*k,col)
        if t>20:
            label(X+(x+t/2)*k,Y+S-(y+t/2)*k-3,str(t),'mid',
                  '#FFFFFF' if col==ocean else ink,True,10)
    c.setDash(2,1.5)
    if not idx:
        for u in [180,300,400]:
            line(X,Y+S-u*k,X+S,Y+S-u*k,ink,.45)
    else:
        line(X,Y+S-180*k,X+S,Y+S-180*k,ink,.45)
        for u in [120,220,240]:
            line(X+k*u,Y,X+k*u,Y+S-180*k,ink,.45)
    c.setDash()
    if not idx:
        line(X+S*.5,Y+19*k,X+S*.5,Y,brick,1.1)
        line(X+S*.5,Y,X+S*.5,Y-8,brick,.65)
        label(X+S/2,6,'19 left for a side of 20','mid',brick,True,9)
    else:
        label(X+S/2,6,'All 22 squares fit','mid',ocean,True,9)
c.save()
