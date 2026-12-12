"""Typeset with pdfLaTeX and add running furniture via ReportLab and pypdf."""
import io
from pathlib import Path
import subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
fonts=Path(reportlab.__file__).parent/'fonts'
pdfmetrics.registerFont(TTFont('Vera',str(fonts/'Vera.ttf')))
pdfmetrics.registerFont(TTFont('VeraBold',str(fonts/'VeraBd.ttf')))

root = Path(__file__).resolve().parent
tmp = root/'tmp'/'pdfs'
out = root/'output'/'pdf'
for path in (tmp, out):
    path.mkdir(parents=True,exist_ok=True)
for _ in range(2):
    subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error',
                    '-output-directory='+str(tmp),'family.tex'], cwd=root,check=True,
                   stdout=subprocess.DEVNULL)
log=(tmp/'family.log').read_text()
assert 'Overfull' not in log and 'undefined references' not in log
doc=PdfWriter(clone_from=tmp/'family.pdf')
titles=['Results','Common test','Adjacent rectangles','General construction',
        'Evaluation','Specht modules','Small parameters','Algebra maps',
        'Rigidity','Verification']
assert len(doc.pages)==len(titles)
for i,page in enumerate(doc.pages,1):
    layer=io.BytesIO()
    c=canvas.Canvas(layer,pagesize=(612,792))
    c.setFillColorRGB(.0,.38,.35)
    c.setFont('VeraBold',8)
    c.drawString(73.44,748,'ORBIT HARMONICS     /     ' + titles[i-1].upper())
    c.setFont('Vera',8)
    c.setFillColorRGB(.25,.34,.4)
    c.drawRightString(538.56,748,'RESEARCH DRAFT     /     12 DEC 2026')
    c.setLineWidth(.5)
    c.setStrokeColorRGB(.68,.78,.78)
    for y in (739,53):
        c.line(73.44,y,538.56,y)
    c.setFont('Vera',8)
    c.drawString(73.44,37,'Counterexamples to Zhu\u2019s graded ideal inclusion')
    c.setFont('VeraBold',8.5)
    c.drawRightString(538.56,37,f'{i:02d}   /   {len(doc.pages)}')
    c.showPage()
    c.save()
    layer.seek(0)
    page.merge_page(PdfReader(layer).pages[0])
doc.write(out/'Zhu-families.pdf')
