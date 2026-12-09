"""Illustration of the compact seven-face counterexample and its hinge obstruction.

The proof uses exact coordinates and inequalities; this drawing is not a premise.
"""
from pathlib import Path
from math import sqrt, atan, sin, cos
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Patch
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "diagrams"
BLUE, ORANGE, INK = "#6D9FC4", "#D99A66", "#243B4E"
vertices = {"P": np.array((10, 10, 10), float)}
for i in range(3):
    vertices[f"X{i}"] = np.array([0 if j == i else -5 for j in range(3)], float)
    vertices[f"Y{i}"] = np.array([-2 if j == i else 0 for j in range(3)], float)
    vertices[f"C{i}"] = np.array([-11 if j == i else 0 for j in range(3)], float)
faces = {"T": ["C0", "C1", "C2"]}
for i in range(3):
    j, k = (i + 1) % 3, (i + 2) % 3
    faces[f"Q{i}"] = ["P", f"X{j}", f"Y{i}", f"X{k}"]
    faces[f"R{i}"] = [f"C{j}", f"C{k}", f"Y{k}", f"X{i}", f"Y{j}"]

# Merely a change of camera axes: the three-fold symmetry axis is vertical.
basis = np.array([[1, -1, 0], [1, 1, -2], [1, 1, 1]], float)
basis /= np.linalg.norm(basis, axis=1)[:, None]
display = {name: basis @ p for name, p in vertices.items()}

fig = plt.figure(figsize=(12, 6.8), facecolor="white")
ax = fig.add_subplot(121, projection="3d")
for name, cycle in faces.items():
    xyz = [display[v] for v in cycle]
    ax.add_collection3d(Poly3DCollection(
        [xyz], facecolors=BLUE if name.startswith("Q") else ORANGE,
        edgecolors=INK, alpha=.82, linewidths=1.0, zsort="average"))
pts = np.array(list(display.values()))
ax.scatter(*pts.T, s=14, color=INK, depthshade=False)
for name in ("P", "C0", "C1", "C2"):
    x, y, z = display[name]
    ax.text(x, y, z + (.7 if name == "P" else -.7), name.replace("C", "C"),
            ha="center", fontsize=11, color=INK)
ax.set(xlim=(-10, 10), ylim=(-10, 10), zlim=(-8, 19))
ax.set_box_aspect((1, 1, 1.35), zoom=1.05)
ax.set_proj_type("ortho")
ax.view_init(elev=15, azim=-55)
ax.set_axis_off()
ax.set_title("Ten vertices · Seven intact faces", fontsize=13, color=INK, pad=6)

ax2 = fig.add_subplot(122)
s = sqrt(43)
H = np.array([[0, 4*s], [-5, -s], [0, 0], [5, -s]])
K = np.array([[-13, -9], [9, -9], [0, 0], [-2, -8], [-4, 0]])
phi = atan(1/4)
rot = np.array([[cos(phi), sin(phi)], [-sin(phi), cos(phi)]])
moving = K @ rot.T
witness = np.array([-16/sqrt(17), 0])

def draw_pair(a, zoom=False):
    a.add_patch(Polygon(H, closed=True, facecolor=BLUE, edgecolor=INK,
                        linewidth=1.2, alpha=.52))
    a.add_patch(Polygon(moving, closed=True, facecolor=ORANGE, edgecolor=INK,
                        linewidth=1.0, alpha=.44))
    edge = np.array([[-4, 0], [-2, -8]]) @ rot.T
    a.plot(*edge.T, color="#B8682A", linewidth=2.5)
    a.plot([-4, 0], [0, 0], color="#346A93", linewidth=2.3, zorder=5)
    a.scatter(*witness, s=35 if not zoom else 45, color="#B8682A",
              edgecolors="white", linewidths=1, zorder=8)
    a.set_aspect("equal")
    a.spines[["top", "right"]].set_visible(False)
    a.spines[["bottom", "left"]].set_color("#A8B6C3")
    a.tick_params(colors="#566A7D", labelsize=9)
    if zoom:
        a.set(xlim=(-4.22, -3.55), ylim=(-.28, .40))
        a.set_xticks([-4, -3.8])
        a.set_yticks([0])
        a.set_title("Interior crossing", fontsize=9, color=INK)
        a.grid(alpha=.16)
    else:
        a.set(xlim=(-15, 11), ylim=(-13, 29))
        a.scatter(0, 0, s=30, color=INK, zorder=9)
        a.text(.7, .5, "Shared hinge", fontsize=10, color=INK)
        a.text(0, 20, "Light\nquadrilateral", ha="center", fontsize=10, color=INK)
        a.text(1, -8, "Dark pentagon", ha="center", fontsize=10, color=INK)
        a.annotate("An edge enters\nthe other face", xy=witness, xytext=(-13, 7),
                   fontsize=10, color="#9B5622",
                   arrowprops=dict(arrowstyle="->", color="#9B5622", lw=1.1))
        a.set_xticks([-10, -5, 0, 5, 10])
        a.set_yticks([-10, 0, 10, 20])
        a.set_xlabel("u", color=INK)
        a.set_ylabel("v", color=INK)

draw_pair(ax2)
ax2.set_title("The overlap mechanism", fontsize=13, color=INK)
inset = ax2.inset_axes([.04, .66, .34, .25])
draw_pair(inset, zoom=True)
fig.suptitle("A vertex-ununfoldable polyhedron with only seven faces",
             x=.055, ha="left", fontsize=17, fontweight="bold", color=INK, y=.98)
fig.text(.055, .925,
         "Three concave quadrilaterals + three concave pentagons + one triangle",
         color="#52677D", fontsize=11)
fig.legend(handles=[
    Patch(facecolor=BLUE, edgecolor=INK, label="Light: three quadrilaterals"),
    Patch(facecolor=ORANGE, edgecolor=INK, label="Dark: three pentagons and the triangle")],
    loc="lower center", bbox_to_anchor=(.5, .055), ncol=2, frameon=False, fontsize=10)
fig.text(.055, .025,
         "Every original light–dark connection forces overlap. The right panel illustrates one rotation; the proof covers all rotations.",
         fontsize=9.6, color=INK)
fig.subplots_adjust(left=.02, right=.98, bottom=.18, top=.87, wspace=.12)
fig.savefig(OUT / "vertex_smaller_counterexample.png", dpi=190, bbox_inches="tight")
fig.savefig(OUT / "vertex_smaller_counterexample.pdf", bbox_inches="tight")
print("Saved diagrams/vertex_smaller_counterexample.png and .pdf")
