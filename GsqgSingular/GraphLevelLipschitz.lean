/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelRestriction

@[expose] public section

/-!
# Lipschitz change of graph potential against a regular error kernel

The error is measured only at vertical heights of size at most four.
An integrable horizontal majorant suffices.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Interval
open GraphKernel (primitive)

variable {e m t r v w : ℝ} {p φ : ℝ → ℝ} {I : Set ℝ} {Z Z' : Event → ℝ}
  {K : ℝ → ℝ → ℝ}

theorem signedDensity_mass (h : Band.Bump e φ) (he : e ≤ 1/10) :
    (∫ y, |signedDensity φ y|) = 2 := by
  have ha (y : ℝ) : |signedDensity φ y| = φ y ^ 2 + φ (-y) ^ 2 := by
    rcases le_total y 0 with hy | hy
    · simp [signedDensity,h.left_zero he hy,abs_pow]
    · simp [signedDensity,h.left_zero he (neg_nonpos.mpr hy),abs_pow]
  simp_rw [ha]
  rw [integral_add h.integrable h.integrable.comp_neg,integral_neg_eq_self (fun y => φ y ^ 2) volume,h.normalized]
  norm_num

theorem primitive_difference {B : ℝ}
    (hB : ∀ u, |u| ≤ 4 → |K r u| ≤ B)
    (hi : Integrable (fun u => window K 4 (r,u))) (hv : |v| ≤ 4) (hw : |w| ≤ 4) :
    |primitive K r v - primitive K r w| ≤ B * |v-w| := by
  rw [← primitive_window (K := K) (r := r) (by norm_num : (0:ℝ) ≤ 4) hv,
    ← primitive_window (K := K) (r := r) (by norm_num : (0:ℝ) ≤ 4) hw,
    primitive,primitive,intervalIntegral.integral_interval_sub_left
      hi.intervalIntegrable hi.intervalIntegrable,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  have h : u ∈ Icc (-4:ℝ) 4 :=
    uIcc_subset_Icc (abs_le.mp hw) (abs_le.mp hv) (uIoc_subset_uIcc hu)
  rw [Real.norm_eq_abs,window,indicator_of_mem h]
  exact hB u (abs_le.mpr h)

theorem separation_difference (ht : ∀ x, ∀ y ∈ bands e,
    |Z ((t,x),y) - Z' ((t,x),y)| ≤ m) (l : ℝ)
    {z q : Point} (hz : z.2 ∈ bands e) (hq : q.2 ∈ bands e) :
    |separation l (slice Z t) z q - separation l (slice Z' t) z q| ≤ 2*m := by
  have h₁ := abs_le.mp (ht z.1 z.2 hz)
  have h₂ := abs_le.mp (ht (z.1-l*q.1) q.2 hq)
  unfold separation slice
  rw [abs_le]
  constructor <;> linarith

/-- The difference is bounded by twice the graph change, times the two
absolute masses. The horizontal majorant may have a long tail. -/
theorem graph_lipschitz (A : Admissible e I p Z) (A' : Admissible e I p Z')
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hK : StripKernel K)
    {T : ℝ → ℝ} (hT : Integrable T) (hB : ∀ r u, |u| ≤ 4 → |K r u| ≤ T r)
    (hd : ∀ x, ∀ y ∈ bands e, |Z ((t,x),y) - Z' ((t,x),y)| ≤ m)
    (l : ℝ) {z : Point} (hz : z.2 ∈ bands e) :
    |graphPotential K l p (slice Z t) z - graphPotential K l p (slice Z' t) z| ≤
      2*m * ((∫ r, T r) * ∫ y, |p y|) := by
  let D (f : Field) (q : Point) := p q.2 * primitive K q.1 (separation l f z q)
  have hD (f : Field) (hf : Integrable (D f) (volume.prod volume)) :
      graphPotential K l p f z = -(∫ q, D f q ∂volume.prod volume) := by
    rw [integral_prod _ hf]
    rfl
  have hI : Integrable (D (slice Z t)) (volume.prod volume) := A.graph_integrable hi hK ht l hz
  have hI' : Integrable (D (slice Z' t)) (volume.prod volume) := A'.graph_integrable hi hK ht l hz
  rw [hD _ hI,hD _ hI',neg_sub_neg,abs_sub_comm,← integral_sub hI hI',← Real.norm_eq_abs,
    ← integral_prod_mul (μ := volume) (ν := volume) T (fun y => |p y|),← integral_const_mul]
  have hw := hK.integrable_window 4
  rw [Measure.volume_eq_prod] at hw
  have hae : ∀ᵐ q : Point ∂volume.prod volume, Integrable (fun u => window K 4 (q.1,u)) :=
    Measure.quasiMeasurePreserving_fst.ae hw.prod_right_ae
  refine norm_integral_le_of_norm_le ((hT.mul_prod A.integrable.abs).const_mul (2*m)) ?_
  filter_upwards [hae] with q hq
  change ‖D (slice Z t) q - D (slice Z' t) q‖ ≤ 2*m * (T q.1 * |p q.2|)
  by_cases hy : q.2 ∈ bands e
  · have h₁ := primitive_difference (hB q.1) hq (A.separation_bound hi ht hz hy l)
      (A'.separation_bound hi ht hz hy l)
    have h₂ := separation_difference hd l hz hy
    have hpos : 0 ≤ T q.1 := (abs_nonneg _).trans (hB q.1 0 (by norm_num))
    unfold D
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hpos))
      (abs_nonneg _)).trans_eq ?_
    ring
  · simp [D,A.support_bands hy]

end GsqgSingular.GraphLevel
