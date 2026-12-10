TECTONIC ?=
FIGURES := ../figures
EDGE := edge/pyramid.pdf
VERTEX := vertex/seven-face-construction.pdf vertex/six-face-lower-bound.pdf \
          vertex/eight-face-block.pdf

.PHONY: pdf check

pdf: $(EDGE) $(VERTEX)

edge/pyramid.pdf: $(FIGURES)/five_face_proof_diagram.pdf $(FIGURES)/vertex_unfolding.pdf
vertex/seven-face-construction.pdf: $(FIGURES)/vertex_smaller_counterexample.pdf
vertex/eight-face-block.pdf: vertex/eight-face-lower-bounds.tex \
    $(FIGURES)/vertex_counterexample.pdf $(FIGURES)/vertex_hinge_obstruction.pdf

%.pdf: %.tex
ifneq ($(strip $(TECTONIC)),)
	cd $(dir $@) && $(TECTONIC) --keep-logs $(notdir $<)
else
	cd $(dir $@) && latexmk -pdf -interaction=nonstopmode -halt-on-error $(notdir $<)
endif

check:
	$(MAKE) -B pdf
	@rg -ni 'undefined|multiply defined|Overfull|LaTeX Error' edge/*.log vertex/*.log; test $$? -eq 1
