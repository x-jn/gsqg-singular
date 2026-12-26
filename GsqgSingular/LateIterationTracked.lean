/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationWindow
public import GsqgSingular.Horizontal.LatticeConvergence

@[expose] public section

/-!
# Continuity of a localized correction on the common interval

The cutoffs are fixed as parameters vary. A single continuous linear
map on the common space represents each full-lattice convolution.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open PacketBudget

variable {I : Set ℝ} [CompactSpace I] {P : Moving} {G : Grid} {K Δ B c : ℝ}
  {E : Set ℝ} [CompactSpace E] {m i : ℕ}
  {X : Type*} [TopologicalSpace X] {Q : X → Moving}
  {u v : ∀ a, (Q a).Paths G K E m} {C : ℤ → ℂ}

theorem pad_add (I : Set ℝ) [CompactSpace I] (u v : P.Paths G K E m) :
    pad I (u+v) = pad I u + pad I v := by
  refine Capped.ext fun j => ContinuousMap.ext fun s => ?_
  rw [pad_apply,coeff_add,coeff_add,add_apply,add_apply,
    pad_apply,pad_apply]

theorem pad_sub (I : Set ℝ) [CompactSpace I] (u v : P.Paths G K E m) :
    pad I (u-v) = pad I u - pad I v := by
  refine Capped.ext fun j => ContinuousMap.ext fun s => ?_
  rw [pad_apply,coeff_sub,coeff_sub,sub_apply,sub_apply,
    pad_apply,pad_apply]

theorem Tracked.add (hu : Tracked I u) (hv : Tracked I v) :
    Tracked I (fun a => u a + v a) := by
  unfold Tracked at *
  simp_rw [pad_add]
  exact hu.add hv

theorem Tracked.sub (hu : Tracked I u) (hv : Tracked I v) :
    Tracked I (fun a => u a - v a) := by
  unfold Tracked at *
  simp_rw [pad_sub]
  exact hu.sub hv

theorem Tracked.coefficient (hu : Tracked I u) (j : ℤ) :
    Continuous fun a => (coeff (u a) j).comp (clamp I (Q a)) := by
  simp_rw [← pad_coeff]
  exact (atIndex G 0 (uniform I) E m j).continuous.comp hu

theorem tracked_finite {s : Set ℤ} (hs : s.Finite)
    (hz : ∀ a j, j ∉ s → coeff (u a) j = 0)
    (hc : ∀ j, Continuous fun a => (coeff (u a) j).comp (clamp I (Q a))) :
    Tracked I u := by
  have h (a : X) : (project G 0 (uniform I) s).map E m (pad I (u a)) = pad I (u a) := by
    refine Capped.ext fun j => ?_
    rw [project_coeff]
    by_cases hj : j ∈ s
    · exact indicator_of_mem hj _
    rw [indicator_of_notMem hj,pad_coeff,hz a j hj]
    rfl
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have ht := tendsto_project (u := fun a => pad I (u a)) (v := pad I (u a))
    (l := 𝓝 a) hs (fun j => by simp_rw [pad_coeff]; exact (hc j).continuousAt)
  simp only [h] at ht
  exact ht

theorem zero_cost {ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (h : Summable (windowCost G m K ρ C)) : Summable (windowCost G m 0 0 C) := by
  refine Summable.of_nonneg_of_le (fun _ => windowCost_nonneg ..) (fun j => ?_) h
  unfold windowCost gridWeight multiplier
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by rw [zero_mul]; exact mul_nonneg hρ (le_min (abs_nonneg _) hK)))
      (by positivity)) (norm_nonneg _)

theorem common_mask (I : Set ℝ) [CompactSpace I] (E : Set ℝ) [CompactSpace E]
    (h : Summable (windowCost G m 0 0 C)) :
    ∃ M : Common I G E m →L[ℂ] Common I G E m,
      ∀ u j, HasSum (fun n => C n • coeff u (j-n)) (coeff (M u) j) := by
  unfold Common
  rw [← ENNReal.ofReal_zero]
  have hw : Admissible (uniform I) 0 0 := ⟨le_rfl,le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩
  exact ⟨hw.mask G E m C,hw.mask_coeff h⟩

theorem Tracked.mask (hu : Tracked I u) (hK : 0 ≤ K)
    (hs : ∀ a, Summable (windowCost G m K (Q a).base C)) :
    Tracked I (fun a => ((Q a).admissible hK).mask G E m C (u a)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨M,hm⟩ := common_mask I E (zero_cost hK (Q x).base_pos.le (hs x))

  have he (a : X) :
      pad I (((Q a).admissible hK).mask G E m C (u a)) = M (pad I (u a)) := by
    refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [pad_apply]
    have h₁ := (ContinuousMap.evalCLM ℂ (clamp I (Q a) t)).hasSum
      (((Q a).admissible hK).mask_coeff (hs a) (u a) j)
    have h₂ := (ContinuousMap.evalCLM ℂ t).hasSum (hm (pad I (u a)) j)
    refine h₁.unique (h₂.congr_fun ?_)
    intro n
    rw [pad_coeff]
    rfl
  simp_rw [he]
  exact (M.continuous.comp hu).continuousAt

theorem Tracked.window (hu : Tracked I u) (hK : 0 ≤ K)
    (hb : ∀ a, CutBound G Δ i m K (Q a).base B c) :
    Tracked I (fun a => LateIteration.window hK Δ i (u a)) :=
  hu.mask hK (fun a => (hb a).summable)

theorem Tracked.window_dx (hu : Tracked I u) (hK : 0 ≤ K)
    (hb : ∀ a, CutBound G Δ i m K (Q a).base B c) :
    Tracked I (fun a => ((Q a).admissible hK).mask G E m
      (dxCoeff G (etaCoeff G Δ i)) (u a)) :=
  hu.mask hK (fun a => (hb a).dx.1)

end GsqgSingular.LateIteration
