/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Quotient
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Uniform smoothing of cell data by a smooth kernel

The input is only integrable. Bounds for all spatial derivatives are in
terms of its L¹ norm. The proof differentiates the kernel, with no
integration by parts against the input.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.PeriodicYoung

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Point × Point → E} {f g : Field}

def integrate (K : Point × Point → E) (f : Field) (z : Point) :=
  ∫ q in cell, f q • K (z,q)

def partialK (K : Point × Point → E) (u : Point × Point) :=
  fderiv ℝ (fun z => K (z,u.2)) u.1

theorem integrate_periodic (hp : ∀ q, Periodic (fun z => K (z,q))) (f : Field) :
    Periodic (integrate K f) := by
  intro z j
  unfold integrate
  exact setIntegral_congr_fun measurableSet_Icc fun q _ => congrArg (f q • ·) (hp q z j)

theorem partialK_periodic (hp : ∀ q, Periodic (fun z => K (z,q))) (q : Point) :
    Periodic (fun z => partialK K (z,q)) := Quotient.periodic_fderiv (hp q)

theorem partialK_smooth (hs : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (partialK K) := by
  have he : partialK K = fun u => (fderiv ℝ K u).comp (ContinuousLinearMap.inl ℝ Point Point) := by
    funext u
    obtain ⟨z,q⟩ := u
    exact ((hs.differentiable (by simp) (z,q)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z q)).fderiv
  rw [he]
  exact (contDiff_infty_iff_fderiv.mp hs).2.clm_comp contDiff_const

omit [NormedSpace ℝ E] in
theorem kernel_bound (hs : Continuous K) (hp : ∀ q, Periodic (fun z => K (z,q))) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, ∀ q ∈ cell, ‖K (z,q)‖ ≤ B := by
  have hc : IsCompact cell := isCompact_Icc
  obtain ⟨B,hB⟩ := (hc.prod hc).exists_bound_of_continuousOn hs.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z q hq
  obtain ⟨y,hy,j,rfl⟩ := Quotient.exists_cell z
  rw [show K (y+lattice j,q) = K (y,q) from hp q y j]
  exact (hB _ ⟨hy,hq⟩).trans (le_max_right _ _)

theorem integrable_kernel (hs : Continuous K) (hp : ∀ q, Periodic (fun z => K (z,q)))
    (hf : IntegrableOn f cell) (z : Point) :
    IntegrableOn (fun q => f q • K (z,q)) cell := by
  obtain ⟨B,_,hB⟩ := kernel_bound hs hp
  have hc : Continuous (fun q => K (z,q)) := hs.comp (continuous_const.prodMk continuous_id)
  refine (hf.norm.mul_const B).mono'
    (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hB z q hq) (norm_nonneg _))

theorem integrate_fderiv (hs : ContDiff ℝ ∞ K) (hp : ∀ q, Periodic (fun z => K (z,q)))
    (hf : IntegrableOn f cell) (z : Point) :
    HasFDerivAt (integrate K f) (integrate (partialK K) f z) z := by
  have hc := (partialK_smooth hs).continuous
  have hq := partialK_periodic hp
  obtain ⟨B,_,hB⟩ := kernel_bound hc hq
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x q => f q • K (x,q)) (F':=fun x q => f q • partialK K (x,q))
    (μ:=volume.restrict cell) (s:=univ) univ_mem
    (Eventually.of_forall fun x => (integrable_kernel hs.continuous hp hf x).aestronglyMeasurable)
    (integrable_kernel hs.continuous hp hf z) (integrable_kernel hc hq hf z).aestronglyMeasurable
    ?_ (hf.norm.mul_const B) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with q he x _
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hB x q he) (norm_nonneg _))
  · filter_upwards with q x _
    have hd : DifferentiableAt ℝ (fun y => K (y,q)) x :=
      (hs.differentiable (by simp) (x,q)).comp x (hasFDerivAt_prodMk_left x q).differentiableAt
    exact hd.hasFDerivAt.const_smul (f q)

theorem integrate_smooth (hs : ContDiff ℝ ∞ K) (hp : ∀ q, Periodic (fun z => K (z,q)))
    (hf : IntegrableOn f cell) : ContDiff ℝ ∞ (integrate K f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (integrate_fderiv hs hp hf z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (integrate_fderiv hs hp hf z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (integrate K f) = integrate (partialK K) f from
      funext fun z => (integrate_fderiv hs hp hf z).fderiv]
    exact ih (partialK_smooth hs) (partialK_periodic hp)

theorem integrate_bound (hs : ContDiff ℝ ∞ K) (hp : ∀ q, Periodic (fun z => K (z,q)))
    (i : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : Field}, IntegrableOn f cell → ∀ z,
      ‖iteratedFDeriv ℝ i (integrate K f) z‖ ≤ B * ∫ q in cell, ‖f q‖ := by
  induction i generalizing E with
  | zero =>
    obtain ⟨B,hB,h⟩ := kernel_bound hs.continuous hp
    refine ⟨B,hB,?_⟩
    intro f hf z
    rw [norm_iteratedFDeriv_zero,mul_comm,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hf.norm.mul_const B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h z q hq) (norm_nonneg _))
  | succ i ih =>
    obtain ⟨B,hB,h⟩ := ih (partialK_smooth hs) (partialK_periodic hp)
    refine ⟨B,hB,?_⟩
    intro f hf z
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (integrate K f) = integrate (partialK K) f from
        funext fun z => (integrate_fderiv hs hp hf z).fderiv]
    exact h hf z

theorem integrate_sub (hs : Continuous K) (hp : ∀ q, Periodic (fun z => K (z,q)))
    (hf : IntegrableOn f cell) (hg : IntegrableOn g cell) :
    integrate K (f-g) = integrate K f - integrate K g := by
  funext z
  simp only [integrate,Pi.sub_apply,sub_smul]
  exact integral_sub (integrable_kernel hs hp hf z) (integrable_kernel hs hp hg z)

end GsqgSingular.PeriodicYoung
