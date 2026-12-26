/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffSplit

@[expose] public section

/-! # Uniform amplitude and initial estimates -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

/-- The summable majorant is uniform in the truncation. -/
theorem amplitude_series (ha : 0 < α) (hb : 0 < b) (hc : 0 < c) (hf : 0 < first)
    (hg : ∀ n, Growth b c C n (g n)) :
    ∃ A : ℕ → ℝ, Summable A ∧ ∀ n i, i ≤ n → |amplitudes α b first g n i| ≤ A i := by
  let A : ℕ → ℝ := fun i => match i with
    | 0 => first ^ α
    | j+1 => H b (j+1) * Real.exp (-(α*c) * L b j)
  refine ⟨A,?_,?_⟩
  · rw [← summable_nat_add_iff 1]
    exact (Subexponential.scale_H hb zero_lt_one 1).summable_exp hb (mul_pos ha hc)
  intro n i hi
  have hp : 0 < amplitudes α b first g n i :=
    amplitude_pos hf fun _ h => (hg n).pos (h.le.trans hi) (right_mem_Icc.mpr (T_pos _).le)
  rw [abs_of_pos hp]
  cases i with
  | zero => exact amplitude_zero.le
  | succ i => exact LayerScale.amplitude_le ha ((hg n).terminal i (Nat.le_of_succ_le hi)).1

theorem remainder_bound (he : Expansion S a q θ) {A : ℕ → ℝ}
    (hA : Summable A) (ha : ∀ n j, j ≤ n → |a n j| ≤ A j)
    (hq : ∀ n j, j ≤ n → ∀ t ∈ Icc 0 S, ∀ z, |q n j t z| ≤ 1) :
    ∃ M ≥ 0, ∀ i n, i ≤ n → ∀ t ∈ Icc 0 S, ∀ z, |rest a q i θ n t z| ≤ M := by
  refine ⟨(∑' j, |A j|) + ∑' j, |A j|,by positivity,?_⟩
  intro i n hi t ht z
  have h (k : ℕ) (hk : k ≤ n) :
      |∑ j ∈ Finset.range (k+1), a n j * q n j t z| ≤ ∑' j, |A j| := by
    rw [← Real.norm_eq_abs]
    apply StripLimit.norm_sum_le_series _ hA
    intro j hj
    have hj' := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq n j hj' t ht z)).trans (ha n j hj')
  change |θ n t z - front a q i n t z| ≤ _
  rw [he.2 n t ht z]
  exact (abs_sub _ _).trans (add_le_add (h n le_rfl) (h i hi))

theorem finite_bound (he : Expansion S a q θ) (i : ℕ)
    {I : Set ℝ} (ht : I ⊆ Icc 0 S) {A : ℕ → ℝ}
    (ha : ∀ n j, j ≤ n → |a n j| ≤ A j)
    (hq : ∀ j, ∃ K > 0, ∀ n, j ≤ n → ∀ t ∈ I,
      ∀ v : List Bool, v.length ≤ m → ∀ x ∈ cell, |differential v (q n j t) x| ≤ K) :
    JetBound (Ici i) I (front a q i) m := by
  choose K hK h using hq
  refine ⟨∑ j ∈ Finset.range (i+1), A j * K j,?_⟩
  intro n hn t ht' v hv x hx
  rw [front_diff he (mem_Ici.mp hn) (ht ht') v]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (mem_Ici.mp hn)
  rw [abs_mul]
  exact mul_le_mul (ha n j hj') (h j n hj' t ht' v hv x hx) (abs_nonneg _)
    ((abs_nonneg _).trans (ha n j hj'))

end GsqgSingular.OffCenter
