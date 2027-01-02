"""Vector figures for ../../note/pseudo-regular.tex. Requires ReportLab."""
from reportlab import rl_config
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

# Keep compressed streams binary, including in Git.
rl_config.useA85 = False

ink, muted, teal, rust = map(HexColor, ('#18334B', '#536C7E', '#006D70', '#AE4929'))
rule = HexColor('#D4DFE4')


def label(c, x, y, text, size=10, col=ink, align='left', bold=False):
    c.setFillColor(col)
    c.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
    getattr(c, {'left': 'drawString', 'right': 'drawRightString',
                'center': 'drawCentredString'}[align])(x, y, text)


def rows():
    c = Canvas('run-schematic.pdf', pagesize=(490, 100), invariant=1)
    c.setTitle('Seven bins in three runs')
    # Integer counts are 3, 6, 4, 14, 8, 9, 4 in units of a common area.
    start = 14
    for j, (counts, d) in enumerate([([3, 6, 4], 1), ([14, 8], 2), ([9, 4], 1)]):
        left = start
        color = [teal, rust, teal][j]
        for n in counts:
            c.setFillColor(color)
            c.rect(start+1, 30, 51*d-2, 7*n/d, stroke=0, fill=1)
            label(c, start+25.5*d, 36, str(n), 10, HexColor('#FFFFFF'), 'center', True)
            start += 51*d
        c.setLineWidth(1)
        c.setStrokeColor(color)
        c.lines([(left+1, 26, left+1, 22), (left+1, 22, start-1, 22),
                 (start-1, 22, start-1, 26)])
        label(c, (left+start)/2, 7, f'Run {j+1}     width '+('h' if d == 1 else '2h'),
              10, color, 'center', True)
    c.save()


def placement():
    c = Canvas('run-placement.pdf', pagesize=(490, 187), invariant=1)
    c.setTitle('Where the run starts go for density 3x squared')
    x0, y0, w, h = 22, 24, 259, 144
    for y in [0, 1, 3, 5]:
        c.setLineWidth(.6)
        c.setStrokeColor(rule)
        c.line(x0, y0+y*h/5, x0+w, y0+y*h/5)
        label(c, x0-7, y0+y*h/5-3, str(y), 9, muted, 'right')
    for x in [0, .25, .5, .75, 1]:
        label(c, x0+x*w, 8, f'{x:g}', 9, muted, 'center')
    for name, fn, col, y, share in [
            ('Small run budget', lambda x: 5*x**4, teal, 153, '96.9%'),
            ('Large run budget', lambda x: 4*x**(1/3)/3, rust, 96, '60.3%'),
            ('Deterministic bins', lambda x: 1, muted, 39, '50.0%')]:
        path = c.beginPath()
        for i in range(1001):
            x = i/1000
            (path.lineTo if i else path.moveTo)(x0+w*x, y0+h*fn(x)/5)
        c.setStrokeColor(col)
        c.setLineWidth(2.1 if col != muted else 1.15)
        if col == muted:
            c.setDash(4, 3)
        c.drawPath(path)
        c.line(302, y+3, 324, y+3)
        c.setDash()
        label(c, 331, y, name, 10.8, col, bold=True)
        label(c, 331, y-16, share+' on the right half', 10, ink)
    c.save()


if __name__ == '__main__':
    rows()
    placement()
