SOURCES := main.tex references.tex $(wildcard sections/*.tex) \
           ../figures/counterexamples.png \
           ../figures/five_face_proof_diagram.pdf \
           ../figures/vertex_unfolding.pdf \
           ../figures/vertex_smaller_counterexample.pdf
TECTONIC ?=

.PHONY: pdf check

pdf: main.pdf

main.pdf: $(SOURCES)
ifneq ($(strip $(TECTONIC)),)
	$(TECTONIC) --keep-logs main.tex
else
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
endif

check:
	$(MAKE) -B main.pdf
	@if rg -ni 'undefined|multiply defined|Overfull|LaTeX Error' main.log; then exit 1; fi
