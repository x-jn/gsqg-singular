# A cascade for the singular generalized SQG equation on the torus

Jianuo Xu, 26 December 2026. English manuscript.

For every real exponent strictly between one and two and every positive prescribed time, the paper constructs a smooth mean-zero datum with that maximal smooth lifespan. The companion Lean development proves existence and the pointwise breakdown laws. The last subsection of the conclusion describes AI assistance, the scope of verification and source credits.

## Building the paper

Extract all files to a single directory. From that directory run

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The output is `main.pdf`. The sources use pdfLaTeX, Latin Modern, the AMS packages, mathtools, geometry, microtype, xcolor, fancyhdr and hyperref. References are typeset directly. No external figures, network access, Lean installation or shell escape are needed. The source package was tested with TeX Live 2026.

Original material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper identifies earlier work and links to the source revisions. Its Lean companion has separate build instructions and preserves the MIT license for the adapted fixed-point modules.
