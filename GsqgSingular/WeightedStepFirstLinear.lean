/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstEnds
public import GsqgSingular.WeightedStepLinear

@[expose] public section

/-!
# Linearity and uniqueness for the first strip

Both boundary equations are complex linear despite the real
representation used to construct the frozen inverse.
-/

noncomputable section

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open scoped ComplexConjugate

variable {α ε R a f k d : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    {X X' N : Course ε M a}

theorem FirstEnds.sub (h : FirstEnds w σ U k X) (h' : FirstEnds w σ U k X') :
    FirstEnds w σ U k (X-X') := by
  constructor
  · intro hk
    simp only [extend_sub,Pi.sub_apply,map_sub,(h.1 hk).1,(h'.1 hk).1,
      (h.1 hk).2,(h'.1 hk).2,sub_zero,and_self]
  · intro hk
    rw [extend_sub,Pi.sub_apply,h.2 hk,h'.2 hk,sub_zero]

theorem FirstEnds.smul (h : FirstEnds w σ U k X) (z : ℂ) :
    FirstEnds w σ U k (z • X) := by
  constructor
  · intro hk
    simp only [extend_smul,Pi.smul_apply,map_smul,graphProjection_smul,
      (h.1 hk).1,(h.1 hk).2,smul_zero,and_self]
  · intro hk
    rw [extend_smul,Pi.smul_apply,h.2 hk,smul_zero]

theorem FirstEnds.unique [IsProbabilityMeasure (density φ)] (ha : a ≤ 0)
    (hf : 0 < f) (hk : 0 < k) (hU : Choice (density φ) (α-1) (f*k) d U Y)
    (hx : IsResponse w (Schedule.frozen a 0 f 0 hf.le le_rfl) k N X)
    (hx' : IsResponse w (Schedule.frozen a 0 f 0 hf.le le_rfl) k N X')
    (h : FirstEnds w σ U k X) (h' : FirstEnds w σ U k X') : X = X' :=
  hx.unique ha hx' (w.embed_injective M
    (((ends_iff_seed w σ ha hf hk hU hx).mp h).trans
      ((ends_iff_seed w σ ha hf hk hU hx').mp h').symm))

theorem signed_smul (F : PositiveFamily ε M a)
    (h : ∀ k hk (z : ℂ) N, F k hk (z • N) = z • F k hk N)
    (k : ℝ) (z : ℂ) (N : Course ε M a) : signed F k (z • N) = z • signed F k N := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [signed_neg F hk,signed_neg F hk,barPath_smul,h,barPath_smul,starRingEnd_self_apply]
  · rw [hk,signed_zero,signed_zero]
    refine ContinuousMap.ext fun t => ?_
    change (0 : Jet (domain ε) M) = z • (0 : Jet (domain ε) M)
    exact (smul_zero z).symm
  · rw [signed_pos F hk,signed_pos F hk,h]

end GsqgSingular.WeightedStep
