"""Embed the two fonts bundled with ReportLab 4 in the vector figures."""
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont


def install():
    path=Path(reportlab.__file__).resolve().parent/'fonts'
    for name,file in [('Vera','Vera.ttf'),('VeraBold','VeraBd.ttf')]:
        pdfmetrics.registerFont(TTFont(name,str(path/file)))


def set_label(c,x,y,t,align,bold,size):
    face='VeraBold' if bold else 'Vera'
    c.setFont(face,size)
    w=pdfmetrics.stringWidth(t,face,size)
    left={'left':x,'mid':x-w/2,'right':x-w}[align]
    assert left>=0 and left+w<=426,(t,left,left+w)
    assert all(ord(a) in pdfmetrics.getFont(face).face.charWidths for a in t),t
