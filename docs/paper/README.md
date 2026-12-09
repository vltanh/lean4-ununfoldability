# Manuscript

[Read the paper](main.pdf), *Edge and vertex ununfoldability of polyhedra*.

The paper gives the sharp size bounds for the edge obstruction, the sharp face bound for the vertex obstruction, and the exact component count for a family of chains. It places these results alongside the literature on convex-faced and geometrically convex polyhedra. The verification section identifies the statements checked in Lean.

## Proofs

| Topic | Full proof |
| --- | --- |
| Edge obstruction, sharp minima, stability, and longitudinal family | [Five-face pyramid](../proof/edge/pyramid.pdf) · [TeX](../proof/edge/pyramid.tex) |
| Intact-face vertex unfolding of polygonal pyramids | [Strip construction](../proof/vertex/unfolding.md) |
| Seven-face vertex obstruction, continuous family, and exact component counts | [Vertex obstruction and chains](../proof/vertex/seven-face-construction.pdf) · [TeX](../proof/vertex/seven-face-construction.tex) |
| Matching lower bound for the vertex face minimum | [Classification and unfolding certificates](../proof/vertex/six-face-lower-bound.pdf) · [TeX](../proof/vertex/six-face-lower-bound.tex) |
| Vertex obstruction used as a block in the chain | [Twelve-vertex construction](../proof/vertex/eight-face-block.pdf) · [TeX](../proof/vertex/eight-face-block.tex) |

## Build

From this directory, run `make` with `latexmk` or `make TECTONIC=tectonic` with Tectonic. Run `make check` with the same compiler to rebuild the main PDF and check the log for reference and layout errors.

[main.tex](main.tex) orders the [sections](sections). The bibliography is in [references.tex](references.tex). The [proof index](../proof/README.md) links to the detailed arguments, and the [supplement build](../proof/Makefile) builds their standalone PDFs.

Run `make -C ../proof check` with the same compiler to rebuild the standalone proof PDFs and check their LaTeX logs.
