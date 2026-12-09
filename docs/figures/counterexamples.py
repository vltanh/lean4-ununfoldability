"""Draw orthographic views of the two counterexamples from their vertices."""

from array import array
from itertools import combinations
from math import ceil, cos, floor, hypot, radians, sin, sqrt
from pathlib import Path

from PIL import Image, ImageColor, ImageDraw, ImageFont

OUT = Path(__file__).resolve().with_suffix(".png")
INK = "#17323A"
SCALE = 2


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def unit(a):
    length = sqrt(dot(a, a))
    return tuple(x / length for x in a)


def point_pixels(vertices, camera, panel_size, position, roll):
    right = unit(cross((0, 0, 1), camera))
    up = cross(camera, right)
    c, s = cos(radians(roll)), sin(radians(roll))
    horizontal = tuple(c * x - s * y for x, y in zip(right, up))
    vertical = tuple(s * x + c * y for x, y in zip(right, up))
    projected = {
        key: (dot(horizontal, xyz), -dot(vertical, xyz), dot(camera, xyz))
        for key, xyz in vertices.items()
    }
    xs, ys, _ = zip(*projected.values())
    width, height = panel_size
    scale = min(width / (max(xs) - min(xs)), height / (max(ys) - min(ys)))
    center_x = (min(xs) + max(xs)) / 2
    center_y = (min(ys) + max(ys)) / 2
    px, py = position
    return {
        key: (px + scale * (x - center_x), py + scale * (y - center_y), d)
        for key, (x, y, d) in projected.items()
    }


def face_normal(points):
    for a, b in combinations(points[1:], 2):
        normal = cross(sub(a, points[0]), sub(b, points[0]))
        if dot(normal, normal) > 1e-12:
            return normal
    raise ValueError("A face must contain three noncollinear points")


def render(vertices, faces, camera, size, position, label_offsets=(), roll=0):
    camera = unit(camera)
    size = tuple(SCALE * n for n in size)
    position = tuple(SCALE * n for n in position)
    points = point_pixels(vertices, camera, size, position, roll)
    width, height = IMAGE.size
    pixels = IMAGE.load()
    depth = array("f", [-float("inf")]) * (width * height)
    visible_face = bytearray(width * height)
    edges = {}

    for index, (cycle, color) in enumerate(faces, 1):
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            edges.setdefault(tuple(sorted((a, b))), set()).add(index)

        # The polygon mask retains the shape of a concave original face.
        face = [points[key] for key in cycle]
        nx, ny, nz = face_normal(face)
        if abs(nz) < 1e-7:
            continue
        x0, y0, z0 = face[0]
        left = floor(min(x for x, _, _ in face))
        top = floor(min(y for _, y, _ in face))
        right = ceil(max(x for x, _, _ in face))
        bottom = ceil(max(y for _, y, _ in face))
        mask = Image.new("1", (right - left + 1, bottom - top + 1))
        ImageDraw.Draw(mask).polygon([(x - left, y - top) for x, y, _ in face], fill=1)
        mask_pixels = mask.load()
        dx, dy = -nx / nz, -ny / nz

        normal = unit(face_normal([vertices[key] for key in cycle]))
        if dot(normal, camera) < 0:
            normal = tuple(-x for x in normal)
        light = unit(tuple(x + y for x, y in zip(camera, (-0.35, -0.28, 0.8))))
        shade = 0.76 + 0.23 * max(0, dot(normal, light))
        fill = tuple(round(shade * channel) for channel in ImageColor.getrgb(color))
        for y in range(top, bottom + 1):
            row_z = z0 + (y - y0) * dy + (left - x0) * dx
            row = y * width
            for x in range(left, right + 1):
                z = row_z + (x - left) * dx
                if mask_pixels[x - left, y - top] and z > depth[row + x]:
                    depth[row + x] = z
                    visible_face[row + x] = index
                    pixels[x, y] = fill

    def is_visible(x, y, incident):
        x, y = round(x), round(y)
        return any(
            visible_face[(y + dy) * width + x + dx] in incident
            for dy in (-1, 0, 1)
            for dx in (-1, 0, 1)
        )

    for (a, b), incident in edges.items():
        x0, y0, _ = points[a]
        x1, y1, _ = points[b]
        samples = max(1, ceil(hypot(x1 - x0, y1 - y0)))
        start = None
        for step in range(samples + 1):
            x = x0 + (x1 - x0) * step / samples
            y = y0 + (y1 - y0) * step / samples
            if is_visible(x, y, incident):
                if start is None:
                    start = x, y
                end = x, y
            elif start is not None:
                DRAW.line([start, end], fill=INK, width=round(2.2 * SCALE))
                start = None
        if start is not None:
            DRAW.line([start, end], fill=INK, width=round(2.2 * SCALE))

    for key, (offset_x, offset_y) in label_offsets:
        x, y, _ = points[key]
        radius = 2.8 * SCALE
        DRAW.ellipse((x - radius, y - radius, x + radius, y + radius), fill=INK)
        DRAW.text(
            (x + offset_x * SCALE, y + offset_y * SCALE), key,
            font=font(18, bold=True), fill=INK, anchor="mm",
        )


def font(size, bold=False):
    name = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
    try:
        return ImageFont.truetype(name, size * SCALE)
    except OSError:
        return ImageFont.load_default(size * SCALE)


def panel(x, color, title, subtitle):
    DRAW.rounded_rectangle(
        (SCALE * x, 8 * SCALE, SCALE * (x + 690), 510 * SCALE),
        radius=22 * SCALE, fill=color,
    )
    DRAW.text(((x + 37) * SCALE, 39 * SCALE), title, font=font(34, bold=True), fill=INK)
    DRAW.text(((x + 38) * SCALE, 89 * SCALE), subtitle, font=font(22), fill="#496369")


def vertex_polyhedron():
    vertices = {"P": (10, 10, 10)}
    for i in range(3):
        vertices[f"X{i}"] = tuple(0 if j == i else -5 for j in range(3))
        vertices[f"Y{i}"] = tuple(-2 if j == i else 0 for j in range(3))
        vertices[f"Z{i}"] = tuple(-11 if j == i else 0 for j in range(3))

    axes = [unit(row) for row in ((1, -1, 0), (1, 1, -2), (1, 1, 1))]
    vertices = {key: tuple(dot(a, p) for a in axes) for key, p in vertices.items()}
    faces = [(("Z0", "Z1", "Z2"), "#C9865C")]
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        faces.append((("P", f"X{j}", f"Y{i}", f"X{k}"), "#75ADAC"))
        faces.append(((f"Z{j}", f"Z{k}", f"Y{k}", f"X{i}", f"Y{j}"), "#E4A373"))
    return vertices, faces


if __name__ == "__main__":
    IMAGE = Image.new("RGB", (1410 * SCALE, 518 * SCALE), "#FFFFFF")
    DRAW = ImageDraw.Draw(IMAGE)
    panel(8, "#EBF4F2", "Edge obstruction", "Five-face pyramid")
    panel(712, "#F9F0E8", "Vertex obstruction", "Seven-face polyhedron")

    pyramid = {
        "A": (0, 0, 0), "B": (35, 0, 0), "C": (29, 1, 0),
        "D": (100, 7, 0), "P": (37, 1, 3),
    }
    edge_faces = [
        ("ABCD", "#E6B787"), ("PAB", "#71ACA8"), ("PBC", "#A2CABC"),
        ("PCD", "#86BDB5"), ("PDA", "#A1CBC0"),
    ]
    render(pyramid, edge_faces, (-1, -0.15, -0.12), (530, 300), (354, 309),
           [("A", (-17, 13)), ("B", (-6, 24)), ("C", (-14, 20)),
            ("D", (18, 6)), ("P", (1, -22))], roll=56)
    render(*vertex_polyhedron(), (0.25, -1.32, 1.75), (525, 338), (1057, 306))

    IMAGE.resize((1410, 518), Image.Resampling.LANCZOS).save(OUT)
