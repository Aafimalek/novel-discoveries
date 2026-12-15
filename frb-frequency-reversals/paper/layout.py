"""Small deterministic ReportLab layout for this research note."""

from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph


class Note:
    def __init__(self, name, topic, title, accent):
        self.c = Canvas(name, pagesize=(612, 792), invariant=1, pageCompression=1)
        self.c.setTitle(title)
        self.c.setAuthor("Aafi Khan Malek with OpenAI Codex")
        self.ink = "#162a3d"
        self.muted = "#496074"
        self.accent = accent
        self.topic = topic
        self.n = 0

    def line(self, x, y, x1, y1, color="#c6d2d9", width=0.6):
        self.c.setStrokeColor(colors.HexColor(color))
        self.c.setLineWidth(width)
        self.c.line(x, y, x1, y1)

    def label(self, x, y, s, size=9, color=None, bold=False, align="left"):
        self.c.setFillColor(colors.HexColor(color or self.ink))
        self.c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
        getattr(
            self.c,
            dict(
                left="drawString", right="drawRightString", center="drawCentredString"
            )[align],
        )(x, y, s)

    def page(self, section):
        if self.n:
            self.end()
            self.c.showPage()
        self.n += 1
        self.label(55, 752, self.topic.upper(), 9, self.accent, True)
        self.label(557, 752, section.upper(), 9, self.muted, False, "right")
        self.line(55, 741, 557, 741, self.accent, 1.3)
        self.line(55, 50, 557, 50)
        self.label(
            55,
            33,
            "RESEARCH NOTE     /     15 DEC 2026     /     NOT PEER REVIEWED",
            8,
            self.muted,
        )
        self.label(557, 33, str(self.n).zfill(2), 9, self.accent, True, "right")
        self.y = 721

    def para(self, s, size=11.15, lead=15.0, font="Times-Roman", color=None, after=8):
        p = Paragraph(
            s,
            ParagraphStyle(
                "note",
                fontName=font,
                fontSize=size,
                leading=lead,
                textColor=colors.HexColor(color or self.ink),
            ),
        )
        _, height = p.wrap(502, 800)
        self.y -= height
        p.drawOn(self.c, 55, self.y)
        self.y -= after

    def title(self, s):
        self.para(s, 23.8, 26.5, "Times-Bold", after=12)
        self.para(
            "Aafi Khan Malek    /    With OpenAI Codex    /    Reproducible computation",
            10,
            13,
            "Helvetica",
            self.muted,
            17,
        )

    def sub(self, s):
        self.y -= 4
        self.para(s, 14, 17, "Helvetica-Bold", self.accent, 6)

    def caption(self, s):
        self.para(s, 9.5, 12.5, "Helvetica", self.muted, 11)

    def table(self, widths, rows):
        assert sum(widths) == 502
        self.y -= 3
        for i, row in enumerate(rows):
            if i == 0 or i % 2 == 0:
                self.c.setFillColor(colors.HexColor(self.ink if not i else "#edf3f5"))
                self.c.rect(55, self.y - 20, 502, 20, fill=1, stroke=0)
            x = 55
            for j, (w, v) in enumerate(zip(widths, row)):
                assert (
                    self.c.stringWidth(
                        v, "Helvetica-Bold" if not i else "Helvetica", 9.6
                    )
                    < w - 10
                ), v
                self.label(
                    x + 7 if not j else x + w - 7,
                    self.y - 13.5,
                    v,
                    9.6,
                    "#ffffff" if not i else self.ink,
                    not i,
                    "right" if j else "left",
                )
                x += w
            self.y -= 20
        self.line(55, self.y, 557, self.y)
        self.y -= 9

    def link(self, desc, url):
        self.para(
            '<link href="' + url + '" color="' + self.accent + '">' + desc + "</link>",
            10,
            12.2,
            "Helvetica",
            after=5,
        )

    def end(self):
        print("page", self.n, "bottom", round(self.y, 1))
        assert self.y >= 48

    def save(self):
        self.end()
        self.c.save()
