# Local verification record

The checks below ran on macOS on 26 December 2026 UTC. Lean 4.37.1 is at `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The manifest pins all external packages. The proof import graph is disjoint from the open bodies in [Challenge](../Challenge.lean).

## Manuscript

The command `python3 -I scripts/paper.py` exited 0. The independent extraction contained 28 TeX files and compiled to 126 pages. All 25 bibliography entries occur in the text. The 401 labels were unique. The final run had no undefined references or citations.

| Output | Local SHA-256 |
| --- | --- |
| Standalone TeX ZIP | `875fe186a82a87d2190ae67e8606a1fe46e784ab79fce66c5d2e157f77835221` |
| TeX-only ZIP | `d59cde1fee38d279295becaa7d29e26d9b1229cd3a5947cf6885d3f6a0cf39ba` |
| Local PDF | `28d50a47cdfda4735638d2ed40860856a9b296b8b0fd8536d8bc21789e063653` |

These refer to the files generated locally. PDF metadata and TeX distributions can change binary output.

## Build of the submitted mathematics

The source digest printed by `scripts/audit.py --all` for the proof at manuscript submission was `e33092b8a4eff93b0c377f562eb0337750cc2e3ba02054db21400c493bdba0ed`. This checkpoint covered 2,859 modules and 368,117 lines.

| Command | Exit | Result |
| --- | --- | --- |
| `lake --no-build build +Mathlib:olean` | 0 | Matching cache |
| `lake build GsqgSingular Solution` | 0 | 13,863 jobs including dependencies |
| `lake build` | 0 | 13,859 jobs including dependencies |
| `lake build Challenge` | 0 | 20 open bodies, isolated from Solution |
| `lake env lean verification/Blowup.lean` | 0 | [26 axiom reports](blowup.txt), including all 20 comparison targets |
| `lake env lean verification/Acceptance.lean` | 0 | [13 reports](acceptance.txt) |
| `lake env lean verification/Selection.lean` | 0 | [14 reports](selection.txt) |
| `lake env lean verification/Gain.lean` | 0 | [7 reports](gain.txt) |
| `lake env lean verification/Frozen.lean` | 0 | [32 reports](frozen.txt) |
| `python3 -I scripts/audit.py --all --axioms verification/*.txt --require-comparison-names` | 0 | 92 reports, all within the three allowed axioms |

The file [Blowup.lean](Blowup.lean) applies the results to particular exponents and times. The [comparison table](Comparison.md) distinguishes the paper consequences from the formal statements.

## Independent statement comparison

On this host `lake check --paranoid --json` and `lake comparator --json` exited 2 because the sandbox requires Linux namespaces. A trusted local run with `lake comparator --inadvisably-no-sandbox --json` exited 1 at the first checkpoint. Lean had shared the proof of a numeral instance in the single-file Challenge and named it separately in the multi-file implementation of `WitnessAt`.

For the published sources the real coefficient two in the witness statements uses an explicit natural-number cast. The common assertion about spatial derivatives has a single definition, `SpatialJets`. The numerical envelope definitions are grouped with `CurlLaws`, so numeral instances share the same context. The statement file remains independent and the [configuration](../comparator.json) retains all 20 targets. The new source digest is `8c84f992cd46d9003c251187af2302151f7fe8dd9912c0068aee9b84f583a797`. The updated specifications built with exit 0 via `lake build Challenge GsqgSingular.QuantitativeSpec`. After normalizing the casts explicitly in the last energy computations, `lake build GsqgSingular Solution` also exited 0 (13,863 jobs).

The [full mechanical preflight](../.github/workflows/palomar.yml) pins the reusable workflow and its pipeline to the same commit. Consult the mechanical report for the particular source revision. No registry decision or independent human verification is claimed here.
