# Sources and licenses

Jianuo Xu, 2026. The original paper and Lean development are distributed under [Creative Commons Attribution 4.0 International](LICENSE). The [paper](paper/conclusion.tex) and [README](README.md) describe the use of AI and the scope of verification.

## The periodic framework

The project adapts portions of Jianuo Xu, [*Finite time singularities for the generalized surface quasi-geostrophic equations between Euler and SQG*](https://hexagonmath.org/2612.07945v1), and its [Lean sources at revision 5315524442723829cee65b04dccfa85617ac1f0a](https://github.com/x-jn/gsqg-blowup/tree/5315524442723829cee65b04dccfa85617ac1f0a), also under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Adaptations include changes to the periodic solution theory, strip estimates, graph coordinates, flow and stretching bounds for the singular range. The Lean namespace and module layout have changed. In particular, the proof of `PreparedYoung.restrict_deriv` in [PreparedYoungKernel.lean](GsqgSingular/PreparedYoungKernel.lean) uses the induction from [`iteratedDeriv_re`](https://github.com/x-jn/gsqg-blowup/blob/5315524442723829cee65b04dccfa85617ac1f0a/Gsqg/CauchyKernel.lean#L106-L122) for complex-valued restrictions.

The strip construction at the SQG endpoint is described in Luis Silvestre, [*Formation of singularities for the surface quasi-geostrophic equation*](https://hexagonmath.org/2612.02082v1). The [companion Lean project at revision 755e0e178984c1e3c1dbb6cde032683c4e329c8e](https://github.com/luissilvestre/sqg-lean/tree/755e0e178984c1e3c1dbb6cde032683c4e329c8e) served as a reference.

In modules adapted from the earlier periodic development, references such as `in:eq`, `ou:local` and `ou:eq` in comments are labels in the cited earlier manuscript. The [statement index](verification/Comparison.md) connects the present paper to the new theorems. The [introduction](paper/intro.tex) also credits the reparametrized flow in Xinyao Xu's [planar SQG work](https://doi.org/10.5281/zenodo.25499189) as a mathematical precedent for the clock argument.

## Brouwer's theorem

The five Lean files in [GsqgSingular/Vendor/Harfe](GsqgSingular/Vendor/Harfe/README.md) are adapted from harfe, [*fixed-point-theorems-lean4* at revision 93a3eed3364281a9dbf9652bb52356a8db65057c](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems). Copyright (c) 2026 harfe. These files retain their [MIT license and notice](GsqgSingular/Vendor/Harfe/LICENSE). The changes update module paths and Mathlib names and add provenance headers. [Schauder.lean](GsqgSingular/Schauder.lean) uses this proof of Brouwer's theorem to implement the fixed-point argument for compact convex sets.

## Toolchain and dependencies

The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin the build environment, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Lean, Mathlib and the other packages retain their own licenses.
