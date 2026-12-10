"""Illustrate the seven-vertex obstruction; this is not a proof input."""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

from convex_faced_seven_vertex_certificate import VERTICES, FACES


ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "docs/figures/convex_faced_seven"


def main():
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 11})
    fig = plt.figure(figsize=(12.8, 5.7), facecolor="white")
    ax = fig.add_subplot(1, 2, 1, projection="3d")
    colors = ["#e1ac67", "#4b92b1", "#a5cedd", "#a5cedd", "#a5cedd",
              "#ecd1a9", "#ecd1a9", "#ecd1a9"]
    # The displayed height is enlarged only to reveal the two shallow caps.
    points = [(x, y, 4 * z) for x, y, z in VERTICES]
    ax.add_collection3d(Poly3DCollection(
        [[points[v] for v in f] for f in FACES], facecolors=colors,
        edgecolors="#203e4a", linewidths=1.1, alpha=0.96))
    for i, p in enumerate(points):
        dx = -0.65 if i == 4 else (0.65 if i == 5 else 0)
        ax.text(p[0] + dx, p[1], p[2] + 0.6, str(i), ha="center", va="center",
                color="#163744", fontsize=11,
                bbox={"facecolor": "white", "alpha": 0.9,
                      "edgecolor": "none", "pad": 0.7})
    ax.set(xlim=(-9, 11), ylim=(-9, 17), zlim=(-5, 5))
    ax.set_box_aspect((20, 26, 10))
    ax.view_init(elev=48, azim=-92)
    ax.set_axis_off()
    ax.set_title("Seven vertices, eight convex faces", fontweight="bold", pad=12)
    ax.text2D(0.5, -0.02, "Height enlarged ×4; all original faces stay intact.",
              transform=ax.transAxes, ha="center", color="#526771", fontsize=10)

    bx = fig.add_subplot(1, 2, 2)
    xy = {4: (-1, 0), 5: (1, 0), 6: (0, 1.7),
          1: (-1.45, 1.15), 2: (0, -0.9),
          0: (1.05, 1.3), 3: (1.9, 1.45)}
    paths = [(4, 6), (4, 1, 6), (4, 5), (4, 2, 5),
             (5, 6), (5, 0, 6), (5, 3, 6)]
    for path in paths:
        bx.plot(*zip(*(xy[v] for v in path)), color="#b6cbd3", lw=1.8, zorder=1)
    cycle = (4, 1, 6, 3, 5, 2, 4)
    bx.plot(*zip(*(xy[v] for v in cycle)), color="#c44a39", lw=3.1, zorder=2)
    offsets = {4: (-.19, -.08), 5: (.20, -.08), 6: (0, .19),
               1: (-.19, .03), 2: (0, -.19), 0: (0, .19), 3: (.18, .08)}
    for i, p in xy.items():
        bx.scatter(*p, s=40, color="#163744", zorder=3)
        dx, dy = offsets[i]
        bx.text(p[0] + dx, p[1] + dy, str(i), ha="center", va="center",
                color="#163744", fontsize=12)
    bx.text(0, .54, "Three forced paths\nform a cut cycle", ha="center",
            va="center", fontsize=11, color="#84372d")
    bx.set(xlim=(-1.95, 2.3), ylim=(-1.35, 2.3), aspect="equal")
    bx.set_axis_off()
    bx.set_title("The obstruction in the original edge graph", fontweight="bold", pad=12)
    bx.text(.5, -.02, "One forced cycle is shown in red. Edges 01 and 23 are omitted.",
            transform=bx.transAxes, ha="center", color="#526771", fontsize=10)
    fig.subplots_adjust(left=.015, right=.98, bottom=.13, top=.9, wspace=.05)
    fig.text(.5, .035, "Each side of triangle 456 must be cut directly or replaced "
             "by one of the displayed cut detours.", ha="center", fontsize=11,
             color="#37515b")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT.with_suffix(".png"), dpi=180, facecolor="white")
    fig.savefig(OUT.with_suffix(".svg"), facecolor="white")
    svg = OUT.with_suffix(".svg")
    svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
    print(OUT.with_suffix(".png"))


if __name__ == "__main__":
    main()
