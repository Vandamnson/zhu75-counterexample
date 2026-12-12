"""Vector illustration of the three component types at q=3."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import reportlab
face=Path(reportlab.__file__).parent/'fonts'
for tag,f in [('Vera','Vera.ttf'),('Bold','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(tag,str(face/f)))
c=canvas.Canvas('components.pdf',pagesize=(446,107),invariant=1)
c.setTitle('Active components at q = 3')
navy,teal,rust,muted,white=[HexColor(z) for z in ('#202E40','#08685F','#a34d20','#97AFB2','#FFFFFF')]
for cx,name,detail,rows,cols,E in [
  (77,'Star','mass 3',[0],[-32,0,32],[(0,0,1),(0,1,1),(0,2,1)]),
  (223,'Small component','mass 4',[-17,17],[-17,17],[(0,0,2),(0,1,1),(1,0,1)]),
  (369,'Large component','mass 6',[-17,17],[-17,17],[(0,0,2),(0,1,1),(1,0,1),(1,1,2)])]:
    c.setFillColor(navy)
    c.setFont('Bold',9.2)
    c.drawCentredString(cx,94,name)
    c.setFont('Vera',8.5)
    c.setFillColor(teal)
    c.drawCentredString(cx,4,detail)
    for i,j,d in E:
        c.setStrokeColor(teal if d==2 else muted)
        for offset in ([-1.75,1.75] if d==2 else [0]):
            c.setLineWidth(1.4)
            c.line(cx+rows[i]+offset,75,cx+cols[j]+offset,31)
    for arr,y,idx in ((rows,75,0),(cols,31,1)):
        for i,x in enumerate(arr):
            old=sum(e[2] for e in E if e[idx]==i)>1
            c.setStrokeColor(navy if old else rust)
            c.setLineWidth(1.25)
            c.setFillColor(navy if old else white)
            c.circle(cx+x,y,5.1 if old else 3.8,stroke=1,fill=1)
c.setStrokeColor(muted)
c.setLineWidth(.45)
for x in (150,296):
    c.line(x,14,x,90)
c.save()
