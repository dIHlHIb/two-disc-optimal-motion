"""Draws paper/figure.pdf and paper/figure.svg (standard library only)."""
import os
from math import cos, pi, sin
from formula import makespan_motion

BLUE, RED, GREY, BLACK = (.10, .33, .65), (.78, .27, .10), (.62, .62, .62), (0, 0, 0)
W, H = 460, 190


class Canvas:
    def __init__(self):
        self.pdf, self.svg = [], []

    def line(self, pts, color, width=1.0, dash=None):
        c = ' '.join('%.3f' % v for v in color)
        body = '%.2f %.2f m ' % pts[0] + ' '.join('%.2f %.2f l' % q for q in pts[1:])
        self.pdf.append('q %s RG %.2f w [%s] 0 d 1 J 1 j %s S Q' % (c, width, dash or '', body))
        self.svg.append('<polyline fill="none" stroke="#%02x%02x%02x" stroke-width="%.2f"%s points="%s"/>' % (
            *(round(255 * v) for v in color), width, ' stroke-dasharray="%s"' % dash if dash else '',
            ' '.join('%.2f,%.2f' % (x, H - y) for x, y in pts)))

    def circle(self, x, y, r, color, width=1.0, dash=None):
        self.line([(x + r * cos(k * pi / 40), y + r * sin(k * pi / 40)) for k in range(81)], color, width, dash)

    def dot(self, x, y, color, r=1.8):
        k = .5523 * r
        c = ' '.join('%.3f' % v for v in color)
        self.pdf.append(('q %s rg %.2f %.2f m ' % (c, x + r, y)) + ' '.join(
            '%.2f %.2f %.2f %.2f %.2f %.2f c' % t for t in (
                (x + r, y + k, x + k, y + r, x, y + r), (x - k, y + r, x - r, y + k, x - r, y),
                (x - r, y - k, x - k, y - r, x, y - r), (x + k, y - r, x + r, y - k, x + r, y))) + ' f Q')
        self.svg.append('<circle cx="%.2f" cy="%.2f" r="%.1f" fill="#%02x%02x%02x"/>' % (
            x, H - y, r, *(round(255 * v) for v in color)))

    def text(self, x, y, s, color=BLACK):
        c = ' '.join('%.3f' % v for v in color)
        self.pdf.append('q %s rg BT /F1 10 Tf %.2f %.2f Td (%s) Tj ET Q' % (c, x, y, s))
        self.svg.append('<text x="%.2f" y="%.2f" font-family="Helvetica,Arial,sans-serif" font-size="10" '
                        'fill="#%02x%02x%02x">%s</text>' % (x, H - y, *(round(255 * v) for v in color), s))

    def save(self, stem):
        stream = '\n'.join(self.pdf).encode()
        objs = [b'<< /Type /Catalog /Pages 2 0 R >>', b'<< /Type /Pages /Kids [3 0 R] /Count 1 >>',
                b'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %d %d] /Contents 4 0 R '
                b'/Resources << /Font << /F1 5 0 R >> >> >>' % (W, H),
                b'<< /Length %d >>\nstream\n' % len(stream) + stream + b'\nendstream',
                b'<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>']
        out, at = b'%PDF-1.4\n', []
        for i, o in enumerate(objs, 1):
            at.append(len(out))
            out += b'%d 0 obj\n' % i + o + b'\nendobj\n'
        xref = len(out)
        out += b'xref\n0 %d\n0000000000 65535 f \n' % (len(objs) + 1)
        out += b''.join(b'%010d 00000 n \n' % a for a in at)
        out += b'trailer\n<< /Size %d /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n' % (len(objs) + 1, xref)
        open(stem + '.pdf', 'wb').write(out)
        open(stem + '.svg', 'w').write(
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d">\n'
            '<rect width="100%%" height="100%%" fill="white"/>\n' % (W, H, 2 * W, 2 * H) + '\n'.join(self.svg) + '\n</svg>\n')


path = makespan_motion((0, 0), (4, 0), (4, 3), (0, 3))
T = path[-1][0]


def at(t):
    for (s, a, b), (u, c, d) in zip(path, path[1:]):
        if u >= t:
            f = (t - s) / (u - s)
            return [tuple(p[i] + f * (q[i] - p[i]) for i in (0, 1)) for p, q in ((a, c), (b, d))]
    return path[-1][1:]


C = Canvas()
S = 27.0
left = lambda q: (48 + S * q[0], 52 + S * q[1])
for k in range(5):
    a, b = at(T * k / 4)
    for q, col, dash in ((a, BLUE, None), (b, RED, '3 2')):
        C.circle(*left(q), S, col, .6, dash)
        C.dot(*left(q), col)
C.line([left(a) for _, a, _ in path], BLUE, 1.8)
C.line([left(b) for _, _, b in path], RED, 1.8, '5 3')
C.text(*left((-.45, -.45)), 'A start', BLUE)
C.text(*left((3.55, -.45)), 'B start', RED)
C.text(*left((3.55, 3.3)), 'A goal', BLUE)
C.text(*left((-.45, 3.3)), 'B goal', RED)
right = lambda q: (340 + S * q[0], 90 + S * q[1])
C.circle(*right((0, 0)), 2 * S, GREY, .9)
C.line([right((-4, 0)), right((4, 0))], GREY, .9, '1.5 2.5')
C.line([right((a[0] - b[0], a[1] - b[1])) for _, a, b in path], BLACK, 1.8)
C.dot(*right((-4, 0)), BLACK)
C.dot(*right((4, 0)), BLACK)
C.text(*right((-.2, -.75)), 'K')
C.text(*right((-4.2, -.55)), 'r0')
C.text(*right((3.8, -.55)), 'r1')
C.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper', 'figure'))
