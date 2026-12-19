"""Render the editable report as an A4 PDF; Python 3.9+ and PyMuPDF 1.26.6."""
import re
from html import escape
from pathlib import Path
import fitz
from verify49 import spider

HERE = Path(__file__).resolve().parent
HTML = HERE / "WJ49-report.html"
CSS = HERE / "report.css"
PDF = HERE / "WJ49-report.pdf"
ACCENT = (0.29, 0.26, 0.67)
RULE = (0.77, 0.80, 0.89)
INK = (0.11, 0.14, 0.31)

def figure(page, rect):
    """Draw all actual edges, plus a dashed ghost of the deleted one."""
    ox, oy = rect.x0, rect.y0
    def pt(x,y):
        return fitz.Point(ox+x,oy+y)
    ry = [27 + 13*(i-1) for i in range(1,12)]
    pos = {0:pt(20,92)}
    for i in range(1,12):
        for t,v in enumerate(range(i,49,11)):
            pos[v] = pt(94 + 64*t,ry[i-1])
    old = pos[45]
    pos[45] = pt(358,9)
    e = spider(11)
    e.remove((34,45))
    e.add((1,45))
    page.draw_rect(rect, color=(0.90,0.91,0.95), fill=(0.98,0.98,0.994), width=0.6)
    for i,j in sorted(e):
        if (i,j) == (1,45):
            continue
        page.draw_line(pos[i],pos[j],color=(0.50,0.55,0.70),width=0.79)
    page.draw_line(pos[34],old,color=(0.54,0.58,0.69),width=1,dashes="[3 3] 0")
    page.draw_circle(old,3,color=(0.54,0.58,0.69),width=0.8)
    page.draw_polyline([pos[1],pt(109,9),pos[45]],color=(0.69,0.37,0.04),width=1.6)
    for n,c in pos.items():
        if n in (1,45):
            bg,fg = (0.98,0.82,0.53), (0.29,0.16,0.03)
        elif n == 0:
            bg,fg = ACCENT,(1,1,1)
        else:
            bg,fg = (0.93,0.94,1),INK
        page.draw_circle(c,5.7,color=(0.57,0.57,0.81),fill=bg,width=0.55)
        s = str(n)
        w = fitz.get_text_length(s,fontname="hebo",fontsize=6.6)
        page.insert_text((c.x-w/2,c.y+2.2),s,fontname="hebo",fontsize=6.6,color=fg)
    page.draw_line(pt(389,39),pt(407,39),color=(0.69,0.37,0.04),width=1.7)
    page.draw_line(pt(389,60),pt(407,60),color=(0.54,0.58,0.69),width=1,dashes="[3 3] 0")
    page.insert_htmlbox(fitz.Rect(ox+411,oy+31,rect.x1-7,oy+50),'<span style="font-size:8pt">新增</span>',scale_low=1)
    page.insert_htmlbox(fitz.Rect(ox+411,oy+52,rect.x1-7,oy+72),'<span style="font-size:8pt">删除</span>',scale_low=1)

def main():
    html = HTML.read_text(encoding="utf-8")
    css = CSS.read_text(encoding="utf-8")
    parts = re.findall(r'<section class="page" id="p\d+" data-label="([^"]+)">(.*?)</section>', html, re.S)
    if len(parts) != 5:
        raise ValueError("Expected five explicit article sections.")
    doc = fitz.open()
    a4 = fitz.paper_rect("a4")
    left, right = 55, a4.width-55
    for i,(name,body) in enumerate(parts,1):
        page = doc.new_page(width=a4.width, height=a4.height)
        page.insert_htmlbox(fitz.Rect(left,28,right,47),'<span style="color:#3b3f74;font-weight:bold;font-size:8.3pt">可复验数学报告　·　TD974B0 / R3</span>',scale_low=1)
        page.draw_line((left,47),(right,47),color=RULE,width=0.6)
        page.draw_line((left,a4.height-43),(right,a4.height-43),color=RULE,width=0.6)
        page.insert_htmlbox(fitz.Rect(left,a4.height-35,right,a4.height-16),f'<span style="color:#3b3f74;font-size:8.3pt">{escape(name)}　/　{i} OF 5</span>',scale_low=1)
        spare,scale = page.insert_htmlbox(fitz.Rect(left,58,right,a4.height-53),body,css=css,scale_low=.93)
        if spare < 0:
            raise ValueError(f"Page {i} overflows.")
        if i == 1:
            key = page.search_for("图 1")
            if len(key) != 1:
                raise ValueError(f"Missing or ambiguous diagram caption: {key!r}")
            y = key[0].y1 + 11
            if y+166 > a4.height-52:
                raise ValueError(f"Diagram collides with footer: {y:g}.")
            figure(page,fitz.Rect(left+2,y,right-2,y+166))
        print(f"Page {i}: scale={scale:.3f}; free={spare:.1f}pt")
    doc.set_toc([[1,name,i] for i,(name,_) in enumerate(parts,1)])
    doc.set_metadata({"title":"49 点树反驳平衡蜘蛛猜想","subject":"Wang–Jahanbani 猜想 1：严格实数谱比值反例","creator":"TD974B0-R3"})
    doc.subset_fonts()
    doc.save(PDF,garbage=4,deflate=True,no_new_id=True)
    print(PDF.name)

if __name__ == "__main__":
    main()
