/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateEvolution
public import GsqgSingular.OffEnergy

@[expose] public section

/-! # All-order spatial bounds with an exterior drift -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

variable {ι : Type*} {I : Set ι} {g : ι → Path} {V : ι → Velocity} {α T : ℝ}
  {p : Path} {v : Velocity} {t : ℝ}

/-- The sole contribution of the exterior field is its weighted
Fourier sum excluding frequency zero. No temporal regularity of v is used. -/
theorem Advected.energy_estimate (h : Advected α T p v) (ha : 1 < α) (hu : α ≤ 2)
    {m : ℕ} {M : ℝ} (ht : t ∈ Icc 0 T)
    (hM : ∀ s ∈ Icc 0 T, extPrice m (v s) ≤ M) :
    hsEnergy m (fourier (p 0)) * Real.exp (-integralCost α m M p t) ≤
      hsEnergy m (fourier (p t)) ∧
    hsEnergy m (fourier (p t)) ≤
      hsEnergy m (fourier (p 0)) * Real.exp (integralCost α m M p t) := by
  refine h.compare ha hu ht fun s hs => ?_
  obtain ⟨h₁,h₂,_⟩ := h.2 s hs
  exact (external_refined m (h.regular hs) h₁ h₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hM s hs) (Exterior.priceConstant_pos m).le) (energy_nonneg _ _))

theorem propagate_sob_of_budget (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ i ∈ I, Advected α T (g i) (V i)) {m : ℕ}
    (hinit : JetBound I {0} g m) (hw : BudgetBound α T I g)
    (hv : VectorBound I (Icc 0 T) V (max m 1 + 2)) :
    SobBound I (Icc 0 T) g m := by
  obtain ⟨B,hB⟩ := hinit.sob (fun i hi t ht => (h i hi).regular
    ((singleton_subset_iff.mpr (left_mem_Icc.mpr (h i hi).1.positive.le)) ht))
  rw [show max m 1 = m - 1 + 1 by omega] at hv
  obtain ⟨M,hM⟩ := hv.extWeight_le fun i hi t ht =>
    ⟨((h i hi).2 t ht).1,((h i hi).2 t ht).2.1⟩
  obtain ⟨R,hR⟩ := hw
  refine ⟨B * Real.exp (4^m * R + T * (Exterior.priceConstant m * |M|)),fun i hi t ht => ?_⟩
  have hh := (h i hi).energy_estimate ha hu ht
    (fun s hs => (extPrice_le_prev m ((h i hi).2 s hs).1 ((h i hi).2 s hs).2.1).trans
      ((hM i hi s hs).trans (le_abs_self _)))
  have hb := hB i hi 0 rfl
  have hc : integralCost α m |M| (g i) t ≤ 4^m * R + T * (Exterior.priceConstant m * |M|) :=
    add_le_add (mul_le_mul_of_nonneg_left (hR i hi t ht) (by positivity))
      (mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (Exterior.priceConstant_pos m).le (abs_nonneg _)))
  exact hh.2.trans (mul_le_mul hb (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le
    ((energy_nonneg _ _).trans hb))

/-- An order m estimate takes m initial derivatives, four derivatives
throughout the slab, and max(m,1)+2 derivatives of the exterior drift. -/
theorem propagate_sob (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ i ∈ I, Advected α T (g i) (V i)) {m : ℕ}
    (hinit : JetBound I {0} g m) (h₄ : JetBound I (Icc 0 T) g 4)
    (hv : VectorBound I (Icc 0 T) V (max m 1 + 2)) :
    SobBound I (Icc 0 T) g m :=
  propagate_sob_of_budget ha hu h hinit (h₄.budget ha hu h) hv

theorem propagate_of_budget (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ i ∈ I, Advected α T (g i) (V i))
    (hinit : ∀ m, JetBound I {0} g m) (hw : BudgetBound α T I g)
    (hv : ∀ m, VectorBound I (Icc 0 T) V m) :
    (∀ m, JetBound I (Icc 0 T) g m) ∧
    (∀ m, VectorBound I (Icc 0 T) (fun i t => Synthesis.velocity α (g i t)) m) := by
  have hr : ∀ i ∈ I, ∀ t ∈ Icc 0 T, SmoothPeriodic (g i t) :=
    fun i hi _ ht => (h i hi).regular ht
  have hm (m : ℕ) : MomentBound I (Icc 0 T) g m :=
    (propagate_sob_of_budget ha hu h (hinit (m+2)) hw (hv _)).moment hr
  exact ⟨fun m => (hm m).jet hr,fun m => (hm (m+1)).velocity hu hr⟩

/-- The constants are uniform over the entire index set. The external
field need not be divergence-free or have temporal derivative bounds. -/
theorem propagate (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ i ∈ I, Advected α T (g i) (V i))
    (hinit : ∀ m, JetBound I {0} g m) (h₄ : JetBound I (Icc 0 T) g 4)
    (hv : ∀ m, VectorBound I (Icc 0 T) V m) :
    (∀ m, JetBound I (Icc 0 T) g m) ∧
    (∀ m, VectorBound I (Icc 0 T) (fun i t => Synthesis.velocity α (g i t)) m) :=
  propagate_of_budget ha hu h hinit (h₄.budget ha hu h) hv

/-! The uniform endpoint integral criterion also works for families.
Only the values of the integrals at time T occur on the right. -/
theorem criterion (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ i ∈ I, Advected α T (g i) (V i))
    (hinit : ∀ m, JetBound I {0} g m)
    (hv : ∀ m, VectorBound I (Icc 0 T) V m) :
    (∀ m, JetBound I (Icc 0 T) g m) ↔
      ∃ B : ℝ, ∀ i ∈ I, budget α (g i) T ≤ B := by
  rw [← budget_iff_endpoint ha hu h]
  exact ⟨fun H => (H 4).budget ha hu h,fun hw =>
    (propagate_of_budget ha hu h hinit hw hv).1⟩

end GsqgSingular.OffCenter
