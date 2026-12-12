"""Rebuild the parameter diagram in vector form. Run in the manuscript folder."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import reportlab

face = Path(reportlab.__file__).parent/'fonts'/'Vera.ttf'
pdfmetrics.registerFont(TTFont('Vera',str(face)))
c=canvas.Canvas('range.pdf',pagesize=(448,172), invariant=1)
c.setTitle('The quotient question for rectangular partitions')
ink,teal,gold,grey = map(HexColor, ['#202E40','#087265','#A95221','#8995A0'])
c.setFont('Vera',8.4)
def mark(x,y,kind):
    c.setLineWidth(.95)
    if kind=='general':
        c.setFillColor(teal)
        c.circle(x,y,2.65,stroke=0,fill=1)
    elif kind=='adjacent':
        c.setFillColor(ink)
        c.rect(x-3.03,y-3.03,6.06,6.06,stroke=0,fill=1)
    elif kind=='graded':
        c.setFillColor(gold)
        c.saveState()
        c.translate(x,y)
        c.rotate(45)
        c.rect(-2.45,-2.45,4.9,4.9,stroke=0,fill=1)
        c.restoreState()
    elif kind=='exception':
        c.setStrokeColor(gold)
        c.setLineWidth(1.7)
        c.line(x-2.85,y-2.85,x+2.85,y+2.85)
        c.line(x-2.85,y+2.85,x+2.85,y-2.85)
    else:
        c.setStrokeColor(grey)
        c.circle(x,y,2.52,stroke=1,fill=0)

X = lambda a: 27+(a-4)*15.55
Y = lambda b: 41+(b-3)*10.15
for b in range(3,15):
    c.setFillColor(ink)
    c.drawRightString(14,Y(b)-2.7,str(b))
    for a in range(b+1,31):
        kind = ('exception' if (a,b)==(4,3) else
                'adjacent' if a==b+1 else
                'general' if a%b>=2 else
                'graded' if b==3 and a%4==2 else 'open')
        mark(X(a),Y(b),kind)
c.setFillColor(ink)
for a in range(4,31):
    c.drawCentredString(X(a),25,str(a))
c.setFont('Vera',9)
c.drawRightString(14,164.8,'b')
c.drawString(441,25,'a')
c.setFont('Vera',8.4)
for x,kind,caption in [(10,'general','remainder ≥ 2'),(103,'adjacent','adjacent failure'), (202,'graded','graded failure'),
                       (290,'exception','inclusion holds'),(380,'open','undecided')]:
    mark(x,7,kind)
    c.setFillColor(ink)
    c.drawString(x+8,4.2,caption)
c.save()
