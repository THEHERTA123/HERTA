from pathlib import Path
from html import escape
import re
import fitz

here = Path(__file__).resolve().parent
source = here / "Friedman201810-nine-65520-appendix.html"
target = source.with_suffix(".pdf")
raw = source.read_text(encoding="utf-8")
parts = re.findall(r'<section class="page" id="p\d+">(.*?)</section>', raw, flags=re.S)
assert len(parts) == 2
css = """
body { font-family: sans-serif; color:#18273a; font-size:10.7pt; line-height:1.49; margin:0; padding:0 }
h1 { color:#15324b; font-size:30pt; line-height:1.2; margin:12pt 0 7pt }
h2 { color:#14384d; font-size:18pt; line-height:1.25; margin:11pt 0 6pt }
h3 { color:#154e59; font-size:12pt; margin:9pt 0 4pt }
p { margin:0 0 8pt }
.deck { color:#36546a; margin:0 0 12pt }
.call { background:#eaf5f3; padding:8pt; border-left:3pt solid #14756a; margin:9pt 0 }
.call p { margin:0 }
a { color:#075b72 }
.eq { color:#14384d; text-align:center; font-family:serif; font-size:12pt; margin:7pt 0 }
.step { color:#14756a; padding-right:6pt }
table { width:100%; border-collapse:collapse; margin:2pt 0 8pt }
table.grid td,table.grid th { border:0.5pt solid #c5d6df; text-align:center; padding:4pt 13pt }
table.grid th { color:#345865; background:#f0f5f7; font-size:9pt }
table.grid td.n { background:#e0f1ec; color:#16483e; font-weight:bold }
table.grid td.empty { background:#f8fafc; color:#8096a8 }
table.grid td.total { background:#f2f7f9; color:#225970 }
.caption { text-align:center; color:#456176; font-size:8.8pt }
table.compare td,table.compare th { border-bottom:0.5pt solid #c5d6df; font-size:9.5pt; vertical-align:top; padding:5pt }
table.compare th { background:#f0f5f7; color:#1d4b5c }
code,pre { font-family:monospace; font-size:8.6pt; color:#20505e }
pre { background:#f0f5f7; margin:5pt 0 7pt; padding:7pt; white-space:pre-wrap }
.small { color:#3f596d; font-size:9.2pt }
.refs { padding-left:19pt; margin:3pt 0 }
.refs li { margin-bottom:4pt }
"""
doc = fitz.open()
page_size = fitz.paper_rect("a4")
left, right = 55, page_size.width - 55
line_color = (0.77, 0.83, 0.87)
for num, part in enumerate(parts, 1):
    header = re.search(r'<div class="mast"><span>(.*?)</span><span>(.*?)</span></div>', part)
    footer = re.search(r'<div class="foot"><span>(.*?)</span><span>(.*?)</span></div>', part)
    assert header and footer
    content = part.replace(header.group(), "").replace(footer.group(), "")
    content = re.sub(r'<caption>(.*?)</caption>\s*</table>',
                     r'</table><p class="caption">\1</p>', content, flags=re.S)
    page = doc.new_page(width=page_size.width, height=page_size.height)
    labels = """
    body { margin:0; color:#36566c; font-family:sans-serif; font-size:8.5pt; font-weight:bold }
    p { margin:0 }
    """
    for row, ypos in ((header, 30), (footer, page_size.height-38)):
        for pos, text in enumerate(row.groups()):
            a = left if pos == 0 else left + 270
            b = left + 269 if pos == 0 else right
            align = "left" if pos == 0 else "right"
            page.insert_htmlbox(fitz.Rect(a, ypos, b, ypos+20),
                                f'<p style="text-align:{align}">{escape(text)}</p>',
                                css=labels, scale_low=1)
    for y in (49, page_size.height-45):
        page.draw_line((left,y),(right,y),color=line_color,width=.75)
    spare, scaling = page.insert_htmlbox(fitz.Rect(left,59,right,page_size.height-58),
                                          content, css=css, scale_low=0.94)
    if spare < 0:
        raise RuntimeError(f"Page {num} did not fit")
    print(f"Page {num}: scale={scaling:.3f}; remaining={spare:.1f} pt")
doc.set_metadata({"title":"九格和积形附录：最小列积是 65,520","subject":"Friedman 2018-10 第一种九格形状：列积下界和 Lean 验证","creator":"TD974B0-R3"})
doc.subset_fonts()
doc.save(target, garbage=4, deflate=True)
print(target.name)

