SHELL := /bin/sh
.PHONY: all check demo paper arxiv clean
all: check paper

check:
	lake build
	lake env lean -DwarningAsError=true Demo.lean
	lake env lean -DwarningAsError=true ConjugacyCheck.lean > verification.log || { cat verification.log; exit 1; }
	python3 scripts/audit.py

demo:
	lake build HarnessLisp.RichLive HarnessLisp.RichRunner
	lake env lean -DwarningAsError=true Demo.lean

paper:
	cd paper && TZ=UTC SOURCE_DATE_EPOCH=1798588800 latexmk -g -pdf -halt-on-error -file-line-error -interaction=nonstopmode main.tex
	@if grep -E 'Overfull|undefined references|Citation .* undefined|Reference .* undefined|Missing character:' paper/main.log; then exit 1; fi

arxiv: paper
	cd paper && python3 -m zipfile -c ../harness-conjugacy-arxiv.zip \
		main.tex model.tex reference.tex specialization.tex matching.tex \
		boundary.tex artifact.tex arxiv.sty main.bbl

clean:
	cd paper && latexmk -c main.tex
	rm -f paper/main.bbl verification.log harness-conjugacy-arxiv.zip
