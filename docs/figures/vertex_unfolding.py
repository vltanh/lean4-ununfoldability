#!/usr/bin/env python3
"""Draw the proved vertex unfolding, preserving all five original faces.

The exact construction is documented in docs/proof/vertex/unfolding.md.
Floating-point coordinates are used only for this illustration.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch, Polygon
import numpy as np


def strip_triangle(x: np.ndarray, y: np.ndarray, z: np.ndarray):
    """Entry x, exit y, third vertex z; return a congruent strip triangle."""
    d = y - x
    median = z - (x + y) / 2
    length = np.linalg.norm(median)
    width = np.linalg.norm(np.cross(d, median)) / length
    rise = -np.dot(d, median) / length
    if not (length > 0 and width > 0):
        raise ValueError("A side triangle is degenerate")
    placed = np.array([[0.0, 0.0], [width, rise], [width / 2, rise / 2 - length]])
    original = np.array([x, y, z])
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        assert np.isclose(
            np.dot(placed[i] - placed[j], placed[i] - placed[j]),
            np.dot(original[i] - original[j], original[i] - original[j]),
            rtol=1e-10,
            atol=1e-10,
        ), "Placement must preserve each side length"
    return placed


def build_layout(n: float):
    if n < 1 or not np.isfinite(n):
        raise ValueError("n must be a finite real number at least 1")
    vertices = np.array(
        [[0, 0, 0], [35 * n, 0, 0], [29 * n, 1, 0], [100 * n, 7, 0], [37 * n, 1, 3]],
        dtype=float,
    )
    base = -vertices[:4, :2]
    cursor = np.zeros(2)
    triangles = []
    contacts = [cursor.copy()]
    for i in range(4):
        placed = strip_triangle(vertices[i], vertices[(i + 1) % 4], vertices[4]) + cursor
        triangles.append(placed)
        cursor = placed[1].copy()
        contacts.append(cursor)
    return base, triangles, np.array(contacts)


def draw(n: float, output: Path):
    base, triangles, contacts = build_layout(n)
    colors = ["#4c78a8", "#f58518", "#54a24b", "#b279a2"]
    names = ["PAB", "PBC", "PCD", "PDA"]
    points = np.vstack([base, *triangles])
    xmin, ymin = points.min(axis=0)
    xmax, ymax = points.max(axis=0)
    pad = max(xmax - xmin, ymax - ymin) * 0.055

    fig, ax = plt.subplots(figsize=(12, 9), constrained_layout=True)
    fig.patch.set_facecolor("#ffffff")
    ax.set_facecolor("#ffffff")
    for i, color in enumerate(colors):
        ax.axvspan(contacts[i, 0], contacts[i + 1, 0], color=color, alpha=0.06, zorder=0)
    for x in contacts[:, 0]:
        ax.axvline(x, color="#b3b9c1", linewidth=0.8, linestyle=(0, (4, 4)), zorder=1)

    ax.add_patch(Polygon(base, closed=True, facecolor="#e9ca85", edgecolor="#70561f", linewidth=1.5, zorder=2))
    for tri, color in zip(triangles, colors):
        ax.add_patch(Polygon(tri, closed=True, facecolor=color, edgecolor=color, alpha=0.78, linewidth=1.6, zorder=3))

    ax.scatter(contacts[:4, 0], contacts[:4, 1], s=31, facecolor="#182333", edgecolor="white", linewidth=0.7, zorder=6)
    offsets = [(-16, 10), (-16, 5), (8, 5), (8, 5)]
    for label, point, offset in zip("ABCD", contacts[:4], offsets):
        ax.annotate(label, point, xytext=offset, textcoords="offset points", fontsize=11, fontweight="bold", color="#182333")
    ax.scatter(*contacts[-1], s=25, facecolor="white", edgecolor="#614070", linewidth=1.1, zorder=6)
    ax.annotate("A′ (separate copy)", contacts[-1], xytext=(-8, -17), textcoords="offset points", ha="right", fontsize=9, color="#614070")

    ax.annotate(
        "Q: intact concave base",
        base.mean(axis=0),
        xytext=(-51 * n, 16 * n),
        fontsize=11,
        ha="center",
        color="#70561f",
        arrowprops={"arrowstyle": "-", "color": "#aa8a44", "linewidth": 0.9},
    )
    for i, tri in enumerate(triangles):
        centroid = tri.mean(axis=0)
        if i == 0:
            location = (-12 * n, -20 * n)
        elif i == 1:
            location = (11 * n, -44 * n)
        elif i == 2:
            location = (29 * n, 18 * n)
        else:
            location = (48 * n, -10 * n)
        ax.annotate(
            names[i], centroid, xytext=location,
            fontsize=10, color=colors[i], ha="center", fontweight="bold",
            arrowprops={"arrowstyle": "-", "color": colors[i], "linewidth": 0.9},
        )

    ax.set_title("A vertex unfolding of all five original faces", loc="left", fontsize=18, fontweight="bold", pad=28, color="#182333")
    ax.text(
        0, 1.025,
        f"n = {n:g}  •  Point connections at A, B, C, D  •  Each triangle occupies its own vertical strip",
        transform=ax.transAxes, fontsize=10.5, color="#526174", va="bottom",
    )
    ax.set_xlim(xmin - pad, xmax + 2 * pad)
    ax.set_ylim(ymin - 1.8 * pad, ymax + pad)
    ax.set_aspect("equal", adjustable="box")
    ax.set_xlabel("Horizontal position", color="#526174")
    ax.set_ylabel("Vertical position", color="#526174")
    ax.tick_params(colors="#6c7785", labelsize=9)
    for spine in ax.spines.values():
        spine.set_visible(False)
    handles = [Patch(facecolor="#e9ca85", edgecolor="#70561f", label="Base Q")]
    handles += [Patch(facecolor=c, edgecolor=c, label=name) for c, name in zip(colors, names)]
    handles += [Line2D([], [], marker="o", linestyle="none", color="#182333", markersize=5, label="Retained vertex")]
    ax.legend(handles=handles, loc="lower left", bbox_to_anchor=(0, -0.16), ncol=6, frameon=False, fontsize=9)
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output.with_suffix(".png"), dpi=180, facecolor="white", bbox_inches="tight")
    fig.savefig(output.with_suffix(".pdf"), facecolor="white", bbox_inches="tight")
    plt.close(fig)
    print(f"Rendered {output.with_suffix('.png')}")
    print(f"Rendered {output.with_suffix('.pdf')}")
    print("The displayed coordinates preserve all side lengths; strip separation is proved in the companion document.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=float, default=1.0)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(""))
    args = parser.parse_args()
    draw(args.n, args.output)
