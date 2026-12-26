/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfilePassive
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Exponentially weighted comparison of two early flows

Replacing the source by its maximum loses the factor 1/σ. An explicit
barrier retains its time dependence. The extra δ in the coefficient
permits a strict boundary comparison.
-/

noncomputable section
open Set Real
open scoped NNReal

namespace GsqgSingular.EarlyProfile

variable {a S L σ δ : ℝ} {K : ℝ≥0} {v w : Velocity}

theorem weighted_comparison {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (ha : a ∈ Icc 0 S) (hf : ∀ r ∈ Icc 0 S, HasDerivWithinAt f (f' r) (Icc 0 S) r)
    (h0 : f a = 0) (hL : 0 ≤ L) (hδ : 0 < δ) (hσ : 0 < σ)
    (hbound : ∀ r ∈ Icc a S, ‖f' r‖ ≤ (K : ℝ) * ‖f r‖ + L * (exp (σ * (S-r)) * δ)) :
    ‖f S‖ ≤ ((L+1)*δ/σ) * (exp (K * S) * exp (σ * (S-a))) := by
  let C := (L+1)*δ/σ
  have hC : 0 < C := by unfold C; positivity
  let B (r : ℝ) := C * (exp (K * (r-a)) * exp (σ * (S-a)) - exp (σ * (S-r)))
  let B' (r : ℝ) := K * B r + (C * K + (L+1)*δ) * exp (σ * (S-r))
  have hd (r : ℝ) : HasDerivAt B (B' r) r := by
    have he : C * σ = (L+1)*δ := div_mul_cancel₀ _ hσ.ne'
    unfold B' B
    rw [← he]
    convert! (((((hasDerivAt_id r).sub_const a).const_mul (K : ℝ)).exp.mul_const
      (exp (σ * (S-a)))).sub (((hasDerivAt_id r).const_sub S).const_mul σ).exp).const_mul C using 1
    simp only [id]
    ring
  have hsub : Icc a S ⊆ Icc 0 S := Icc_subset_Icc_left ha.1
  have hcmp : ‖f S‖ ≤ B S := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      ((HasDerivWithinAt.continuousOn hf).mono hsub)
      (f' := f') (fun r hr => (hf r (hsub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (Ico_subset_Ico_left ha.1 hr))) ?_ hd ?_ (right_mem_Icc.mpr ha.2)
    · simp [h0, B]
    · intro r hr heq
      refine (hbound r (Ico_subset_Icc_self hr)).trans_lt ?_
      rw [heq]
      unfold B'
      apply add_lt_add_right
      rw [show L * (exp (σ * (S-r)) * δ) = L * δ * exp (σ * (S-r)) by ring]
      apply mul_lt_mul_of_pos_right _ (exp_pos _)
      linarith only [hδ, mul_nonneg hC.le (NNReal.coe_nonneg K)]
  refine hcmp.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  refine (sub_le_self _ (exp_pos _).le).trans ?_
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_self _ ha.1) (NNReal.coe_nonneg _))) (exp_pos _).le

theorem Drift.dist_path (hv : Drift S K v) (hw : Drift S K w)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hσ : 0 < σ)
    (hb : ∀ r ∈ Icc 0 S, ∀ x, dist (v r x) (w r x) ≤ L * (exp (σ * (S-r)) * δ))
    (s : Icc 0 S) (x : Point) :
    dist (hv.path s x S) (hw.path s x S) ≤
      ((L+1)*δ/σ) * (exp (K * S) * exp (σ * (S-s))) := by
  rw [dist_eq_norm]
  refine weighted_comparison (K := K) (f := fun r => hv.path s x r - hw.path s x r)
    (f' := fun r => v r (hv.path s x r) - w r (hw.path s x r)) s.property
    (fun r hr => (hv.path_solves s x r hr).sub (hw.path_solves s x r hr))
    (by rw [hv.path_start, hw.path_start, sub_self]) hL hδ hσ ?_
  intro r hr
  have hr' : r ∈ Icc 0 S := ⟨s.property.1.trans hr.1,hr.2⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (dist_triangle _ (v r (hw.path s x r)) _).trans
    (add_le_add ((hv.lip r hr').dist_le_mul _ _) (hb _ hr' _))

/-- The same weight works for a whole data family at fixed scales. -/
def exponent (K G : ℝ≥0) (L S : ℝ) : ℝ :=
  2 * ((G : ℝ) + 1) * (L + 1) * exp (K * S)

theorem exponent_pos (K G : ℝ≥0) (hL : 0 ≤ L) (S : ℝ) : 0 < exponent K G L S := by
  unfold exponent
  positivity

theorem Drift.weighted_pull {G : ℝ≥0} {g : Field} (hv : Drift S K v) (hw : Drift S K w)
    (hS : 0 ≤ S) (hL : 0 ≤ L) (hδ : 0 < δ) (hg : LipschitzWith G g)
    (hσ : exponent K G L S ≤ σ)
    (hb : ∀ r ∈ Icc 0 S, ∀ x, dist (v r x) (w r x) ≤ L * (exp (σ * (S-r)) * δ))
    (s : Icc 0 S) (x : Point) :
    dist (exp (-(σ * (S-s))) * hv.pull hS g s x)
      (exp (-(σ * (S-s))) * hw.pull hS g s x) ≤ δ / 2 := by
  have hσ' := (exponent_pos K G hL S).trans_le hσ
  rw [hv.pull_apply hS g s.property, hw.pull_apply hS g s.property, dist_eq_norm,
    ← mul_sub, norm_mul, Real.norm_of_nonneg (exp_pos _).le, ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left
    ((hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (hv.dist_path hw hL hδ hσ' hb s x) (NNReal.coe_nonneg G))) (exp_pos _).le).trans ?_
  calc
    _ = (2 * (G : ℝ) * (L+1) * exp (K * S)) / σ * (δ/2) := by
      rw [exp_neg]
      field_simp
    _ ≤ 1 * (δ/2) := by
      refine mul_le_mul_of_nonneg_right ((div_le_one hσ').mpr (le_trans ?_ hσ)) (by positivity)
      unfold exponent
      gcongr
      linarith
    _ = _ := one_mul _

end GsqgSingular.EarlyProfile

