/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticExact
public import GsqgSingular.GraphLevelLatticeTrace

@[expose] public section

/-!
# Transport of a physical source trace from the slow graph to the corrected graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph GraphLevel

variable {P : Moving} {G : Grid} {K α ε ν β l : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1) (Bhat : C(P.Time,ℝ))
    {E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m}
    {f v b : P.Paths G K (domain ε) m} {s : P.Time} {Ψ Ψb : Field}

theorem sourceTrace (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (hβ : β = ν * Bhat s) (he : Exterior s l ν E₀ E₁ f v Ψ Ψb)
    (hb : Lattice.SourceTrace P.interval f b s l ν β Ψb) :
    Lattice.SourceTrace P.interval (f+v) (b + increment w hr Bhat E₀ E₁ f v) s l ν β Ψ := by
  intro y
  obtain ⟨c,hc⟩ := hb y
  refine ⟨c,fun x => ?_⟩
  rw [Lattice.graph_add P.interval b]
  have e := increment_exact w hr Bhat hf hv hβ he x y
  unfold sample at e
  rw [hc x] at e
  linear_combination e


theorem sourceTrace_plain (S : Moving.Stretch P)
    (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (hβ : β = ν * Bhat s) (he : Exterior s l ν E₀ E₁ f v Ψ Ψb)
    (hb : Lattice.SourceTrace P.interval f b s l ν β Ψb) :
    Lattice.SourceTrace P.interval (f+v)
      (S.toPlain (b + increment w hr Bhat E₀ E₁ f v)) s l ν β Ψ := by
  intro y
  obtain ⟨c,hc⟩ := sourceTrace w hr Bhat hf hv hβ he hb y
  refine ⟨c,fun x => ?_⟩
  let z := b + increment w hr Bhat E₀ E₁ f v
  have h (j : ℤ) : coeff (S.toPlain z) j s = coeff z j s := by rw [S.coeff_toPlain]
  rw [Lattice.graph_congr P.interval h x y.val]
  exact hc x

end GsqgSingular.LateAnalytic
