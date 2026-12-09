# Manuscript

[Read the paper](main.pdf), *Edge and vertex ununfoldability of polyhedra*.

The paper gives the sharp size bounds for the edge obstruction, the sharp face bound for the vertex obstruction, and the exact component count for a family of chains. It places these results alongside the literature on convex-faced and geometrically convex polyhedra. The verification section identifies the statements checked in Lean.

## Proofs

| Topic | Full proof |
| --- | --- |
| Edge obstruction, sharp minima, stability, and longitudinal family | [Five-face pyramid](../../paper/pyramid.pdf) · [TeX](../../paper/pyramid.tex) |
| Intact-face vertex unfolding of polygonal pyramids | [Strip construction](../VERTEX_UNFOLDING.md) |
| Seven-face vertex obstruction, continuous family, and exact component counts | [Vertex obstruction and chains](../../paper/vertex_strengthening.pdf) · [TeX](../../paper/vertex_strengthening.tex) |
| Matching lower bound for the vertex face minimum | [Classification and unfolding certificates](../../paper/vertex_minimum_faces.pdf) · [TeX](../../paper/vertex_minimum_faces.tex) |
| Vertex obstruction used as a block in the chain | [Twelve-vertex construction](../../paper/vertex_ununfoldability.pdf) · [TeX](../../paper/vertex_ununfoldability.tex) |

## Build

From this directory, run `make` with `latexmk` or `make TECTONIC=tectonic` with Tectonic. Run `make check` with the same compiler to rebuild the main PDF and check the log for reference and layout errors.

[main.tex](main.tex) orders the [sections](sections/). The bibliography is in [references.tex](references.tex).
