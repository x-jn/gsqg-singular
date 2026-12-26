/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateDerivative
public import GsqgSingular.OffPropagateExternal
public import GsqgSingular.OffEnergyWeight

@[expose] public section

/-! # Two-sided Sobolev comparison on the full physical slab -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

variable {ι : Type*} {I : Set ι} {g : ι → Path} {V : ι → Velocity} {α T : ℝ}
  {p : Path} {v : Velocity} {t : ℝ}

theorem Advected.regular (h : Advected α T p v) (ht : t ∈ Icc 0 T) :
    SmoothPeriodic (p t) := h.1.slice ht

/-- The scalar Wiener integral is finite on each smooth slab. -/
def budget (α : ℝ) (p : Path) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, (wiener α (p s)).toReal

def BudgetBound (α T : ℝ) (I : Set ι) (g : ι → Path) : Prop :=
  ∃ B : ℝ, ∀ i ∈ I, ∀ t ∈ Icc 0 T, budget α (g i) t ≤ B

theorem Advected.budget_valid (h : Advected α T p v) (ha : 1 < α) (hu : α ≤ 2)
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => (wiener α (p s)).toReal) volume 0 t :=
  ((Wiener.continuousOn ha hu h.1).mono
    (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

theorem budget_iff_endpoint (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ i ∈ I, Advected α T (g i) (V i)) :
    BudgetBound α T I g ↔ ∃ B : ℝ, ∀ i ∈ I, budget α (g i) T ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun i hi => hB i hi T (right_mem_Icc.mpr (h i hi).1.positive.le)⟩
  · rintro ⟨B,hB⟩
    refine ⟨B,fun i hi t ht => le_trans ?_ (hB i hi)⟩
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      ((h i hi).budget_valid ha hu (right_mem_Icc.mpr (h i hi).1.positive.le))

theorem JetBound.budget (h₄ : JetBound I (Icc 0 T) g 4)
    (ha : 1 < α) (hu : α ≤ 2) (h : ∀ i ∈ I, Advected α T (g i) (V i)) :
    BudgetBound α T I g := by
  obtain ⟨P,hP⟩ := h₄.sob (fun i hi _ ht => (h i hi).regular ht)
  let K := Wiener.embedding * Real.sqrt P
  have hk : 0 ≤ K := mul_nonneg Wiener.embedding_pos.le (Real.sqrt_nonneg P)
  refine ⟨T * K,fun i hi t ht => ?_⟩
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : (wiener α (g i s)).toReal ≤ K := by
    have hs' := Icc_subset_Icc_right ht.2 hs
    exact (Wiener.le_h4_of_smooth ha hu ((h i hi).regular hs')).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hP i hi s hs')) Wiener.embedding_pos.le)
  refine (intervalIntegral.integral_mono_on ht.1 ((h i hi).budget_valid ha hu ht)
    (intervalIntegrable_const (c := K)) hb).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht.2 hk

/-- The lower comparison is obtained by applying the same linear
differential inequality to the negative of the energy. It does not
require an assumption that the energy be positive or nonzero. -/
theorem comparison {E K : ℝ → ℝ} (ht : 0 ≤ t)
    (hE : ContinuousOn E (Icc 0 t)) (hK : ContinuousOn K (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt E d s ∧ |d| ≤ K s * E s) :
    E 0 * Real.exp (-(∫ s in (0:ℝ)..t, K s)) ≤ E t ∧
    E t ≤ E 0 * Real.exp (∫ s in (0:ℝ)..t, K s) := by
  constructor
  · have hl := Lifetime.gronwall ht hE.neg hK.neg (fun s hs => by
      obtain ⟨d,hd,hb⟩ := hd s hs
      refine ⟨-d,hd.neg,?_⟩
      change -d ≤ -K s * -E s
      rw [neg_mul_neg]
      exact (neg_le_abs _).trans hb)
    change -E t ≤ -E 0 * Real.exp (∫ s in (0:ℝ)..t, -K s) at hl
    rw [intervalIntegral.integral_neg,neg_mul,neg_le_neg_iff] at hl
    exact hl
  · exact Lifetime.gronwall ht hE hK (fun s hs => by
      obtain ⟨d,hd,hb⟩ := hd s hs
      exact ⟨d,hd,(le_abs_self _).trans hb⟩)

/-- The exponent controlling variation of the squared Sobolev norm.
M bounds the exterior Fourier sum with weight |k| ρₖ^(m-1). -/
def integralCost (α : ℝ) (m : ℕ) (M : ℝ) (p : Path) (t : ℝ) : ℝ :=
  4^m * budget α p t + t * (Exterior.priceConstant m * M)

theorem Advected.compare (h : Advected α T p v) (ha : 1 < α) (hu : α ≤ 2)
    {m : ℕ} {M : ℝ} (ht : t ∈ Icc 0 T)
    (he : ∀ s ∈ Icc 0 T, |driftRate m (p s) (v s)| ≤
      Exterior.priceConstant m * M * hsEnergy m (fourier (p s))) :
    hsEnergy m (fourier (p 0)) * Real.exp (-integralCost α m M p t) ≤
      hsEnergy m (fourier (p t)) ∧
    hsEnergy m (fourier (p t)) ≤
      hsEnergy m (fourier (p 0)) * Real.exp (integralCost α m M p t) := by
  let E (s : ℝ) := hsEnergy m (fourier (p s))
  let K (s : ℝ) := 4^m * (wiener α (p s)).toReal + Exterior.priceConstant m * M
  have hE : ContinuousOn E (Icc 0 t) := fun _ hs =>
    (h.hs_derivative hu m (Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  have hK : ContinuousOn K (Icc 0 t) :=
    (continuousOn_const.mul ((Wiener.continuousOn ha hu h.1).mono
      (Icc_subset_Icc_right ht.2))).add continuousOn_const

  have hi : (∫ s in (0:ℝ)..t, K s) = integralCost α m M p t := by
    unfold K integralCost budget
    rw [intervalIntegral.integral_add ((h.budget_valid ha hu ht).const_mul (4^m))
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ d, HasDerivAt E d s ∧ |d| ≤ K s * E s := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hr := h.regular hs'
    refine ⟨_, (h.hs_derivative hu m hs').hasDerivAt (Icc_mem_nhds hs.1
      (hs.2.trans_le ht.2)), (abs_add_le _ _).trans ?_⟩
    unfold K
    rw [add_mul,← Wiener.tsum_eq ha hu hr]
    exact add_le_add
      (abs_energyRate_le ha hu m (Synthesis.moments hr) (Synthesis.fourier_symmetric _))
      (he s hs')
  rw [← hi]
  exact comparison ht.1 hE hK hd

end GsqgSingular.OffCenter
