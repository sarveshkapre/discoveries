"""Draw the three middle-letter slices of the nested rule using ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as ink
p = Canvas("slices.pdf", pagesize=(462,146), invariant=1)
p.setTitle("Three sections of one layer")
p.setAuthor("Sarvesh Kapre")
black, muted, one, zero, rec = "#172B38", "#52606B", "#0A7069", "#EEF2F3", "#F2BD52"
def rect(x,y,w,h,c):
    p.setFillColor(ink(c))
    p.rect(x,y,w,h,stroke=0,fill=1)
def label(x,y,s,font="Helvetica",size=8,color=black):
    p.setFillColor(ink(color))
    p.setFont(font,size)
    p.drawCentredString(x,y,s)
for j,name in enumerate(["Low center", "Middle center", "High center"]):
    a=31+151*j
    b=29
    label(a+45,131,name,"Helvetica-Bold",10)
    rect(a,b,90,90,zero)
    if j==0:
        rect(a,b,57,18,one)
        rect(a,b,18,57,one)
    elif j==1:
        rect(a,b,57,57,one)
        rect(a+33,b+33,24,24,rec)
    else:
        rect(a,b,90,90,one)
        rect(a+57,b+57,33,33,zero)
    p.setStrokeColor(ink("#899DA1"))
    p.setLineWidth(.6)
    p.rect(a,b,90,90,stroke=1,fill=0)
    for v in [33,57]:
        p.setDash(1.2,1.4)
        p.line(a+v,b,a+v,b+90);p.line(a,b+v,a+90,b+v)
        p.setDash()
    for k,u in enumerate(["L","M","H"]):
        x=[16.5,45,73.5][k]
        label(a+x,b-10,u,color=muted)
        label(a-8,b+x-3,u,color=muted)
    if j==0:
        label(a+18,b-10,"","Helvetica")
    label(a+45,5,"right letter",size=8,color=muted)
    p.saveState();p.translate(a-17,b+45);p.rotate(90)
    label(0,0,"left letter",size=8,color=muted)
    p.restoreState()
p.showPage()
p.save()
