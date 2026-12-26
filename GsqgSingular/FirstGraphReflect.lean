/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelSymmetry
public import GsqgSingular.GraphLevelErrorOperator

@[expose] public section

/-!
# Reflection of the periodic correction

The horizontal cell includes both endpoints. Its characteristic
function is exactly even. In particular there is no endpoint term
in the vertical derivatives of the cropped kernel.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped ComplexConjugate
namespace GsqgSingular.FirstGraph
open GraphLevel GraphLevel.ErrorMode

theorem neg_cell : MeasurePreserving Neg.neg (volume.restrict cell)
    (volume.restrict cell) := by
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h := hp.restrict_preimage
    (show MeasurableSet cell from measurableSet_Icc)
  have he : Neg.neg ⁻¹' cell = cell := by
    ext z
    change (-(Real.pi,Real.pi) ≤ -z ∧ -z ≤ (Real.pi,Real.pi)) ↔
      (-(Real.pi,Real.pi) ≤ z ∧ z ≤ (Real.pi,Real.pi))
    rw [neg_le_neg_iff,neg_le]
    exact and_comm
  rwa [he] at h

theorem balanced_even (α : ℝ) : Function.Even (Riesz.balanced α) := by
  intro z
  unfold Riesz.balanced
  congr 1
  rw [← neg_cell.integral_comp measurableEmbedding_neg (fun w => Riesz.planeDiff α w (-z))]
  exact integral_congr_ae (ae_of_all _ fun w => by
    simp only [Riesz.planeDiff,Riesz.G,GraphKernel.potential,Prod.fst_neg,Prod.snd_neg,neg_sq]
    rw [show -z.1 - -w.1 = -(z.1 - w.1) by abel, show -z.2 - -w.2 = -(z.2 - w.2) by abel,
      neg_sq,neg_sq])

theorem green_even (α : ℝ) : Function.Even (Riesz.periodicGreen α) := by
  intro z
  unfold Riesz.periodicGreen Riesz.images
  rw [← (Equiv.neg Mode).tsum_eq (fun j => Riesz.balanced α (-z + lattice j))]
  refine tsum_congr fun j => ?_
  have h : lattice (-j) = -lattice j := by ext <;> simp [lattice]
  rw [Equiv.neg_apply,h,← neg_add,balanced_even α]

theorem periodic_even (α δ r v : ℝ) :
    periodicKernel α δ (-r) (-v) = periodicKernel α δ r v := by
  unfold periodicKernel scaledKernel
  rw [show (-r,-v) = -(r,v) from rfl,smul_neg,green_even α]

theorem periodError_even (α L δ r : ℝ) :
    periodError α L δ (-r) = fun t => periodError α L δ r (-t) := by
  funext v
  have he : -r ∈ periodInterval L ↔ r ∈ periodInterval L := by
    unfold periodInterval
    rw [mem_Icc,mem_Icc,← abs_le,← abs_le,abs_neg]
  have hp := periodic_even α δ r (-v)
  rw [neg_neg] at hp
  by_cases h : r ∈ periodInterval L <;>
    simp [periodError,onPeriod,he,h,hp,Riesz.G,GraphKernel.potential]

theorem jet_neg (n : ℕ) (α L δ : ℝ) (z : Point) :
    ErrorMode.jet n α L δ (-z) = (-1:ℝ)^n * ErrorMode.jet n α L δ z := by
  by_cases h : |z.2| < 4
  · rw [jet_apply _ _ _ _ (show |(-z).2| < 4 by simpa using h),
      jet_apply _ _ _ _ h,Prod.fst_neg,Prod.snd_neg,periodError_even,iteratedDeriv_comp_neg,
      neg_neg,smul_eq_mul]
  · have h₁ : -z ∉ region := by simpa [region] using h
    have h₂ : z ∉ region := h
    simp [ErrorMode.jet,h₁,h₂]

theorem correction_reflect {q : ℝ → ℝ} (hq : Function.Odd q)
    (n : ℕ) (α L δ y : ℝ) (z : Point) :
    coefficient n α L δ (fun t => (q t:ℂ)) (-y) (-z) =
      (-1:ℂ)^(n+1) * coefficient n α L δ (fun t => (q t:ℂ)) y z := by
  rw [coefficient,coefficient,Prod.snd_neg,show -y - -z.2 = -(y-z.2) by ring,
    hq _,jet_neg]
  push_cast
  rw [pow_succ]
  ring

variable {ι : Type*} [Fintype ι] {q : ℝ → ℝ} {χ : ℝ → ℝ}

theorem periodic_mode_conj (α L δ : ℝ) (q : ℝ → ℝ) (ω : ℝ)
    (k : ι → ℝ) (u : ι → ℝ → ℂ) (y : ℝ) :
    mode α L δ (fun t => (q t:ℂ)) ω (-k) (fun i t => conj (u i t)) y =
      conj (mode α L δ (fun t => (q t:ℂ)) ω k u y) := by
  rw [mode,mode,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [density,GraphKernel.delta_conj,coefficient]

theorem line_mode_conj (α c : ℝ) (χ q : ℝ → ℝ) (ω : ℝ)
    (k : ι → ℝ) (u : ι → ℝ → ℂ) (y : ℝ) :
    GraphKernel.mode α c χ (fun t => (q t:ℂ)) ω (-k) (fun i t => conj (u i t)) y =
      conj (GraphKernel.mode α c χ (fun t => (q t:ℂ)) ω k u y) := by
  simp_rw [GraphKernel.mode,GraphKernel.density_conj,integral_conj]

variable [Nonempty ι]

theorem periodic_mode_reflect (hq : Function.Odd q)
    (α L δ ω : ℝ) (k : ι → ℝ) (u : ι → ℝ → ℂ) (y : ℝ) :
    mode α L δ (fun t => (q t:ℂ)) ω (-k) (fun i => GraphKernel.oddInput (u i)) (-y) =
      mode α L δ (fun t => (q t:ℂ)) ω k u y := by
  rw [mode,mode,← GraphKernel.strip_neg.integral_comp measurableEmbedding_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [density,Pi.neg_apply,GraphKernel.delta_reflect,Finset.prod_neg,Finset.card_univ,
    correction_reflect hq,Nat.sub_add_cancel Fintype.card_pos]
  rw [mul_mul_mul_comm,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

theorem line_mode_reflect (hχ : Function.Even χ) (hq : Function.Odd q)
    (α c ω : ℝ) (k : ι → ℝ) (u : ι → ℝ → ℂ) (y : ℝ) :
    GraphKernel.mode α c χ (fun t => (q t:ℂ)) ω (-k)
      (fun i => GraphKernel.oddInput (u i)) (-y) =
      GraphKernel.mode α c χ (fun t => (q t:ℂ)) ω k u y := by
  rw [GraphKernel.mode,GraphKernel.mode,← GraphKernel.strip_neg.integral_comp measurableEmbedding_neg]
  exact integral_congr_ae (ae_of_all _ (GraphKernel.density_reflect hχ hq _ _ _ _ _ _))

end GsqgSingular.FirstGraph
