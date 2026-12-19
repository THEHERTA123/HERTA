from pathlib import Path
import re
import fitz

base=Path(__file__).resolve().parent
body=(base/"A193574-Hoft.html").read_text(encoding="utf-8")
sections=re.findall(r'<section class="page" id="p\d+">(.*?)</section>',body,re.S)
assert len(sections)==3
css="""
body { font-family: sans-serif; color:#182934; font-size:11pt; line-height:1.43 }
h1 { color:#0c5d5a; font-size:34pt; margin:2pt 0 3pt; line-height:1.12 }
h2 { color:#086a65; font-size:17pt; margin:11pt 0 7pt }
p { margin:0 0 9pt }
.sub { font-size:15pt; margin:0 0 14pt }
.small { color:#086a65; font-size:9pt }
.call { background:#eaf4f3; border-left:2.5pt solid #086a65; padding:10pt; margin:2pt 0 9pt }
.call p { margin:0 0 3pt }
.eq { text-align:center; font-family:serif; color:#134d50; font-size:13pt; margin:5pt 0 8pt }
a { color:#086a65 }
code, pre {font-family:monospace; color:#22526c; font-size:8.6pt}
pre {background:#edf3f7; padding:8pt; white-space:pre-wrap}
"""
out=fitz.open()
a4=fitz.paper_rect("a4")
left,right=55,a4.width-55
h=a4.height
label="body {margin:0;color:#086a65;font-family:sans-serif;font-size:9pt}p{margin:0}"
for i, contents in enumerate(sections,1):
    p=out.new_page(width=a4.width,height=h)
    for y, lbls in ((27,("数学研究札记  /  初等数论","OEIS A193574")),(h-35,("中文复验稿  ·  2026-12-19",f"{i}  /  3"))):
        for right_aligned, val in enumerate(lbls):
            x0,x1=(left+280,right) if right_aligned else (left,left+270)
            r=p.insert_htmlbox(fitz.Rect(x0,y,x1,y+17),f'<p style="text-align:{"right" if right_aligned else "left"}">{val}</p>',css=label,scale_low=1)
            assert r[0]>=0
    for y in (48,h-45):
        p.draw_line((left,y),(right,y),color=(.68,.78,.80),width=.65)
    spare,scale=p.insert_htmlbox(fitz.Rect(left,67,right,h-62),contents,css=css,scale_low=.91)
    if spare<0: raise RuntimeError(f"Page {i} did not fit")
    print(f"page {i}: scale={scale:.3f}; bottom clearance={spare:.1f} pt")
out.set_metadata({"title":"最小缺失因子：OEIS A193574 第 (4) 问的证明","subject":"中文初等数论研究札记；纸笔证明与 Lean 复验"})
out.subset_fonts()
out.save(base/"A193574-Hoft-HTML.pdf",deflate=True,garbage=4)

