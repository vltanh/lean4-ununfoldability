"""Exact input geometry; illustrative plots for the convex-faced research note.

The theorem proofs are in paper/convex_faced_vertex_progress.md.  This script
illustrates a six-face strip layout and one orientation of the obstruction;
neither image is a computational certificate for a universal assertion.
"""

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
import numpy as np


OUT = Path(__file__).resolve().parent
COLORS = ["#347b98", "#e4a03b", "#8b78b5", "#4d9f83", "#c76d76", "#657a9f"]
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42})


def vertex(bits):
    # Rational parallelepiped: u=(2,0,0), v=(1,3/2,0), w=(1/2,3/10,6/5).
    return np.array([2, 0, 0]) * int(bits[0]) + np.array([1, 1.5, 0]) * int(bits[1]) + np.array([.5, .3, 1.2]) * int(bits[2])


FACE_LABELS = [
    ["000", "100", "101", "001"],
    ["100", "110", "111", "101"],
    ["001", "101", "111", "011"],
    ["000", "001", "011", "010"],
    ["010", "011", "111", "110"],
    ["000", "010", "110", "100"],
]
PORTS = ["100", "101", "111", "001", "011", "110", "010"]


def strip_layout():
    layout, current, previous_out = [], np.zeros(2), 0
    for labels, incoming, outgoing in zip(FACE_LABELS, PORTS, PORTS[1:]):
        points = np.array([vertex(label) for label in labels])
        ia, ib = labels.index(incoming), labels.index(outgoing)
        origin = points[ia]
        u = points[(ia + 1) % 4] - origin
        v = points[(ia - 1) % 4] - origin
        normal = np.cross(u, v)
        normal /= np.linalg.norm(normal)
        if (ia - ib) % 4 == 2:
            axis = np.cross(normal, u - v)
            axis *= np.sign(np.dot(axis, u))
        else:
            to_exit = points[ib] - origin
            other = v if (ib - ia) % 4 == 1 else u
            axis = to_exit - np.dot(to_exit, other) / np.dot(other, other) * other
        axis /= np.linalg.norm(axis)
        vertical = np.cross(normal, axis)
        local = np.column_stack(((points - origin) @ axis, (points - origin) @ vertical))
        width = local[ib, 0]
        assert width > 0 and local[:, 0].min() > -1e-10 and local[:, 0].max() < width + 1e-10
        left = [j for j in range(4) if j != ia and abs(local[j, 0]) < 1e-9]
        incoming_sign = int(np.sign(local[left[0], 1])) if left else 0
        if incoming_sign and incoming_sign == previous_out:
            local[:, 1] *= -1
        right = [j for j in range(4) if j != ib and abs(local[j, 0] - width) < 1e-9]
        previous_out = int(np.sign(local[right[0], 1] - local[ib, 1])) if right else 0
        absolute = local + current
        layout.append((absolute, current.copy(), absolute[ib].copy()))
        current = absolute[ib].copy()
    return layout


def save_strip():
    fig = plt.figure(figsize=(11.6, 3.4), layout="constrained")
    left = fig.add_subplot(1, 2, 1, projection="3d")
    right = fig.add_subplot(1, 2, 2)
    faces = [np.array([vertex(x) for x in labels]) for labels in FACE_LABELS]
    left.add_collection3d(Poly3DCollection(faces, facecolors=COLORS, edgecolors="#243341", linewidths=.9, alpha=.86))
    left.set_xlim(0, 3.5); left.set_ylim(0, 1.8); left.set_zlim(0, 1.2)
    left.set_box_aspect((3.5, 1.8, 1.2), zoom=.82)
    left.view_init(elev=25, azim=-55)
    left.set_axis_off()
    for i in range(3):
        center = np.mean(faces[i], axis=0)
        left.text(*center, f"Q{i+1}", ha="center", va="center", weight="bold", color="#172c3b")
    left.set_title("Six original parallelogram faces", loc="left", fontsize=11)
    layout = strip_layout()
    low = min(p[:, 1].min() for p, _, _ in layout) - .35
    high = max(p[:, 1].max() for p, _, _ in layout) + .35
    for i, (points, start, end) in enumerate(layout):
        right.add_patch(Polygon(points, facecolor=COLORS[i], edgecolor="#243341", alpha=.72, linewidth=1))
        center = points.mean(axis=0)
        right.text(*center, f"Q{i+1}", ha="center", va="center", fontsize=9)
        if i:
            right.plot([start[0], start[0]], [low, high], color="#9fa8b0", lw=.7, ls="--", zorder=0)
            right.plot(*start, "o", ms=3.5, color="#142a3a")
    right.autoscale_view()
    right.set_ylim(low, high)
    right.set_aspect("equal")
    right.set_axis_off()
    right.set_title("One face per strip; point hinges only", loc="left", fontsize=11)
    fig.savefig(OUT / "convex_faced_strip.pdf", bbox_inches="tight")
    fig.savefig(OUT / "convex_faced_strip.png", dpi=180, bbox_inches="tight")
    plt.close(fig)


def save_obstruction():
    m, t = 4, 2 / 3
    middle = np.array([[-1., 0], [1., 0], [m + 1., 1], [-m - 1., 1]])
    leaf_local = np.array([[0., 0], [2., 0], [m + 2., 1], [-m, 1]])
    left_leaf = np.array([-1., 0]) - leaf_local
    right_leaf = left_leaf * np.array([-1., 1])
    fig, ax = plt.subplots(figsize=(9.5, 3.2), layout="constrained")
    for shape, color, label in [(middle, "#8fa9b7", "Middle"), (left_leaf, "#428ba3", "Left leaf"), (right_leaf, "#d89146", "Right leaf")]:
        ax.add_patch(Polygon(shape, facecolor=color, edgecolor=color, alpha=.42, lw=1.5, label=label))
    ax.plot([-1, 1], [0, 0], "o", color="#223544", ms=4)
    ax.text(-1.05, .11, "A", ha="right", weight="bold")
    ax.text(1.05, .11, "B", ha="left", weight="bold")
    ax.plot(0, -t, "o", color="#921f32", ms=5, zorder=5)
    ax.annotate(r"$p=(0,-2/3)$", xy=(0, -t), xytext=(1.2, -1.6),
                arrowprops={"arrowstyle": "->", "color": "#921f32", "lw": .9}, color="#921f32")
    ax.set_xlim(-7.3, 7.3); ax.set_ylim(-1.85, 1.3)
    ax.set_aspect("equal"); ax.set_axis_off()
    ax.legend(loc="upper right", frameon=False, ncol=3, bbox_to_anchor=(1, 1.32))
    ax.set_title("Prescribed chain: three congruent trapezoids", loc="left", pad=28, fontsize=11)
    fig.savefig(OUT / "convex_trapezoid_obstruction.pdf", bbox_inches="tight")
    fig.savefig(OUT / "convex_trapezoid_obstruction.png", dpi=180, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    save_strip()
    save_obstruction()
