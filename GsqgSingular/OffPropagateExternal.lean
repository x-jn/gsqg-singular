/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateJets
public import GsqgSingular.OffEnergyDefs

@[expose] public section

/-! # Fourier cost of a smooth exterior velocity -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

variable {ι : Type*} {I : Set ι} {J : Set ℝ} {V : ι → Velocity} {m : ℕ}

/-- The cost of the drift in the order m energy only requires a fixed
number of extra spatial derivatives on the drift. -/
theorem VectorBound.extWeight_le (h : VectorBound I J V (m+1+2))
    (hr : ∀ i ∈ I, ∀ t ∈ J, ContDiff ℝ ∞ (V i t) ∧ Periodic (V i t)) :
    ∃ M : ℝ, ∀ i ∈ I, ∀ t ∈ J, extWeight m (V i t) ≤ M := by
  have h₁ : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (fun x => (V i t x).1) :=
    fun i hi t ht => ⟨(hr i hi t ht).1.fst,
      fun x k => congrArg Prod.fst ((hr i hi t ht).2 x k)⟩
  have h₂ : ∀ i ∈ I, ∀ t ∈ J, SmoothPeriodic (fun x => (V i t x).2) :=
    fun i hi t ht => ⟨(hr i hi t ht).1.snd,
      fun x k => congrArg Prod.snd ((hr i hi t ht).2 x k)⟩
  obtain ⟨X,hX⟩ := (h.1.sob h₁).moment h₁
  obtain ⟨Y,hY⟩ := (h.2.sob h₂).moment h₂
  refine ⟨X+Y,fun i hi t ht => ?_⟩
  unfold extWeight Decay.weight
  simp_rw [mul_add]
  rw [(Decay.summable_fourier (h₁ i hi t ht) (m+1)).tsum_add
    (Decay.summable_fourier (h₂ i hi t ht) (m+1))]
  exact add_le_add (hX i hi t ht) (hY i hi t ht)

end GsqgSingular.OffCenter
