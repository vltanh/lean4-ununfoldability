#!/usr/bin/env python3
"""Illustrate the proved octahedral strip net; this is not a verifier."""
from pathlib import Path
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
import numpy as np


def main():
    root = Path(__file__).resolve().parents[2]
    destination = root / "docs" / "figures"
    destination.mkdir(exist_ok=True)
    a = math.sqrt(3)
    shift = 1 - math.sqrt(3) / 2
    height = math.sqrt(5) / 2
    lower = np.array([(i*a, 0) for i in range(4)])
    upper = np.array([(i*a+shift, height) for i in range(4)])
    band = []
    for i in range(3):
        band.extend([[lower[i], lower[i+1], upper[i+1]],
                     [lower[i], upper[i+1], upper[i]]])
    bottom = [lower[0], lower[1], np.array([a/2, -1.5])]
    top = [upper[2], upper[3], np.array([shift+2.5*a, height+1.5])]

    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10})
    fig = plt.figure(figsize=(12, 5.2), layout="constrained")
    spatial = fig.add_subplot(121, projection="3d")
    plane = fig.add_subplot(122)
    colors = ["#72b8be", "#b9dfe1"] * 3
    blue, orange = "#729cce", "#e8a45b"
    theta = np.arange(3) * 2*math.pi/3
    b = np.column_stack((np.cos(theta), np.sin(theta), np.zeros(3)))
    u = np.column_stack((np.cos(theta+math.pi/6),
                         np.sin(theta+math.pi/6), np.ones(3)))
    lateral = []
    for i in range(3):
        j = (i+1) % 3
        lateral.extend([[b[i], b[j], u[j]], [b[i], u[j], u[i]]])
    mesh = Poly3DCollection(lateral + [b.tolist(), u.tolist()],
                            facecolors=colors + [blue, orange],
                            edgecolors="#173447", linewidths=1, alpha=.80)
    spatial.add_collection3d(mesh)
    for i in range(3):
        spatial.text(*b[i], f"  b{i}", color="#173447")
        spatial.text(*u[i], f"  u{i}", color="#173447")
    spatial.set_xlim(-1.15, 1.15)
    spatial.set_ylim(-1.15, 1.15)
    spatial.set_zlim(-.1, 1.2)
    spatial.set_box_aspect((2, 2, 1.2))
    spatial.view_init(elev=23, azim=-53)
    spatial.set_axis_off()
    spatial.set_title("Nonconvex twisted prism\n30° twist; radius = height = 1", pad=5)

    for poly, color in zip(band + [bottom, top], colors + [blue, orange]):
        plane.add_patch(Polygon(poly, closed=True, facecolor=color,
                                edgecolor="#173447", linewidth=1.1))
    for y, label in [(0, "$y=0$"), (height, "$y=H$")]:
        plane.axhline(y, color="#677886", linewidth=.8, linestyle="--", zorder=0)
        plane.text(-.3, y, label, ha="right", va="center", color="#435765")
    for i, point in enumerate(lower):
        plane.annotate(f"b{i}" if i < 3 else "b0′", point,
                       xytext=(0, -14), textcoords="offset points", ha="center")
    for i, point in enumerate(upper):
        plane.annotate(f"u{i}" if i < 3 else "u0′", point,
                       xytext=(0, 7), textcoords="offset points", ha="center")
    plane.annotate("b2′", bottom[2], xytext=(0,-14),
                   textcoords="offset points", ha="center")
    plane.annotate("u1′", top[2], xytext=(0,7),
                   textcoords="offset points", ha="center")
    plane.text(2.7, height/2, "Six side triangles", ha="center", va="center", fontsize=11,
               bbox={"facecolor":"white", "edgecolor":"none", "alpha":.80, "pad":3})
    plane.text(a/2, -.6, "Lower base", ha="center", color="#173447")
    plane.text(shift+2.5*a, height+.55, "Upper base", ha="center", color="#173447")
    plane.set_xlim(-.7, 3*a+.6)
    plane.set_ylim(-1.85, height+1.85)
    plane.set_aspect("equal")
    plane.set_axis_off()
    plane.set_title("Proved edge unfolding\nThree disjoint horizontal regions")
    for suffix in ("svg", "png"):
        path = destination / f"six_vertex_strip.{suffix}"
        fig.savefig(path, dpi=180, facecolor="white")
        print(path)
    plt.close(fig)


if __name__ == "__main__":
    main()
