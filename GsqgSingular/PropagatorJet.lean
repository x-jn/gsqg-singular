module

public import GsqgSingular.PropagatorPhase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Absorbing the highest vertical derivative in ev:jets

Use the maximum of the numerator up to the observation time. This
allows any nondecreasing weight, even if it jumps. The jet itself
is measured by the supremum over an arbitrary family of evaluations.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : ℝ → E →L[ℝ] E} {F X : ℝ → E} {x : E}
    {a b u s t k m W B C I : ℝ} {J w ρ : ℝ → ℝ}

private theorem absorb_jet {d W : ℝ} (hd : 0 ≤ d) (hm : C * (1/m) ≤ 1/2)
    (h : d ≤ I * W + (C * d + B * W) * (1/m)) :
    d ≤ 2 * (I + B * (1/m)) * W := by
  linarith only [h,mul_le_mul_of_nonneg_right hm hd]

/-- Write J(r) for the unweighted supremum of the jet, I for the
initial weighted bound, B for the contribution from the source and
lower derivatives, and C for the small coefficient on J. -/
theorem jet_window (D : Y → E →L[ℝ] H)
    (hX : Solves A F a b u x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hk : 0 ≤ k) (hm : 0 < m) (hW : 0 ≤ W) (hB : 0 ≤ B) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hw : MonotoneOn w (Icc s t)) (hw₀ : 0 ≤ w t)
    (hc : ContinuousOn ρ (Icc s t))
    (hρ : ∀ v ∈ Icc s t, ∀ r ∈ Icc s v, m * (v-r) ≤ ρ r - ρ v)
    (hj : ContinuousOn J (Icc s t))
    (hJ : ∀ r ∈ Icc s t, IsGreatest (range (fun y => ‖D y (X r)‖)) (J r))
    (hi : Real.exp (ρ s*k) * W * J s ≤ I * w s)
    (hsmall : C * (1/m) ≤ 1/2)
    (h : ∀ y, ∀ᵐ r ∂volume.restrict (Icc s t), ∃ z, ⟪D y (X r),z⟫ = 0 ∧
      Real.exp (ρ r*k) * W * ‖D y (A r (X r) + F r) - z‖ ≤
        (C * (Real.exp (ρ r*k) * W * J r) + B * w r) * k) :
    Real.exp (ρ t*k) * W * J t ≤ 2 * (I + B * (1/m)) * w t := by
  let d := fun r => Real.exp (ρ r*k) * W * J r
  have hd : ContinuousOn d (Icc s t) :=
    (((hc.mul continuousOn_const).rexp).mul continuousOn_const).mul hj
  have hs' := left_mem_Icc.mpr ht.1
  have ht' := right_mem_Icc.mpr ht.1
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs'⟩ hd
  obtain ⟨y,hy⟩ := (hJ v hv).1
  change ‖D y (X v)‖ = J v at hy
  have hd₀ : 0 ≤ d v := by
    unfold d
    rw [← hy]
    positivity
  have hM : 0 ≤ C * d v + B * w t := by positivity
  have h₀ : Real.exp (ρ s*k) * W * ‖D y (X s)‖ ≤ I * w t := by
    have he : ‖D y (X s)‖ ≤ J s := (hJ s hs').2 (mem_range_self y)
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (hi.trans (mul_le_mul_of_nonneg_left (hw hs' ht' ht.1) hI))
  have hp := weighted_phase (D y) hX hs ⟨hv.1,hv.2.trans ht.2⟩ hk hm hW hM (hρ v hv)
  have hq : Real.exp (ρ v*k) * W * ‖D y (X v)‖ ≤
      Real.exp (ρ s*k) * W * ‖D y (X s)‖ + (C * d v + B * w t) * (1/m) := by
    apply hp
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hv.2) (h y)] with r hr hr'
    obtain ⟨z,hz,hz'⟩ := hr'
    have hr₀ := Icc_subset_Icc_right hv.2 hr
    exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (hmax hr₀) hC)
        (mul_le_mul_of_nonneg_left (hw hr₀ ht' hr₀.2) hB)) hk)⟩
  rw [hy] at hq
  exact (hmax ht').trans (absorb_jet hd₀ hsmall (hq.trans (add_le_add h₀ le_rfl)))

variable {α β δ μ η V Z D₀ : ℝ}

/-- The two terms with δ need only one absorption inequality when the
weight ratio η is at most μ δ. -/
theorem jet_lower_small (hm : 0 < m) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hμ : 0 ≤ μ) (hη : η ≤ μ * δ) (hsmall : C * (1/m) * δ^β ≤ 1/4) :
    C * (1/m) * δ^(β-1) * η ≤ μ / 4 := by
  calc
    _ ≤ C * (1/m) * δ^(β-1) * (μ * δ) :=
      mul_le_mul_of_nonneg_left hη (by positivity)
    _ = C * (1/m) * δ^β * μ := by rw [Real.rpow_sub_one hδ.ne']; field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall hμ).trans_eq (by ring)

/-- The local estimate ev:lj with Z carrying the early contribution,
V the sum of lower-order norms including fᵛ, and D₀ = r₀ aʲ.
Here C includes the upper bound for the factor λ. -/
theorem ev_lj_window (D : Y → E →L[ℝ] H)
    (hX : Solves A F a b u x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hk : 0 ≤ k) (hm : 0 < m) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hμ : 0 ≤ μ) (hη₀ : 0 ≤ η) (hη : η ≤ μ * δ)
    (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hD : 0 ≤ D₀)
    (hw : MonotoneOn w (Icc s t)) (hw₀ : 0 ≤ w t)
    (hc : ContinuousOn ρ (Icc s t))
    (hρ : ∀ v ∈ Icc s t, ∀ r ∈ Icc s v, m * (v-r) ≤ ρ r - ρ v)
    (hj : ContinuousOn J (Icc s t))
    (hJ : ∀ r ∈ Icc s t, IsGreatest (range (fun y => ‖D y (X r)‖)) (J r))
    (hi : Real.exp (ρ s*k) * W * J s ≤ (μ/4 * V + Z) * w s)
    (hsmall : C * (1/m) * δ^β ≤ 1/4)
    (h : ∀ y, ∀ᵐ r ∂volume.restrict (Icc s t), ∃ z, ⟪D y (X r),z⟫ = 0 ∧
      Real.exp (ρ r*k) * W * ‖D y (A r (X r) + F r) - z‖ ≤
        (C * δ^β * (Real.exp (ρ r*k) * W * J r) +
          C * (D₀ + δ^(β-1) * η * V) * w r) * k) :
    Real.exp (ρ t*k) * W * J t ≤ (μ * V + 2 * (C * (1/m)) * D₀ + 2 * Z) * w t := by
  have hsmall' : C * δ^β * (1/m) ≤ 1/2 := by linarith only [hsmall]
  have h₁ := jet_window D hX hs ht hk hm hW
    (by positivity : 0 ≤ C * (D₀ + δ^(β-1) * η * V)) (by positivity : 0 ≤ C * δ^β)
    (by positivity : 0 ≤ μ/4 * V + Z) hw hw₀ hc hρ hj hJ hi hsmall' h
  have h₂ := jet_lower_small hm hC hδ hμ hη hsmall
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_right h₂ hV]) hw₀)

end GsqgSingular.Propagator
