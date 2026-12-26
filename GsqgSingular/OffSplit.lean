/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffRows
public import GsqgSingular.OffGeometrySpec
public import GsqgSingular.OffPropagateDefs

@[expose] public section

/-! # Inner and outer parts at a fixed layer -/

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

/-- A finite sum ending with the fixed component i. -/
def front (a : StripLimit.Amplitude) (q : StripLimit.Profile) (i n : ℕ) : Path :=
  fun t x => ∑ j ∈ Finset.range (i+1), a n j * q n j t x

def rest (a : StripLimit.Amplitude) (q : StripLimit.Profile) (i : ℕ)
    (θ : ℕ → Path) (n : ℕ) : Path :=
  fun t => θ n t - front a q i n t

theorem split_at (a : StripLimit.Amplitude) (q : StripLimit.Profile) (i : ℕ)
    (θ : ℕ → Path) (n : ℕ) (t : ℝ) :
    θ n t = front a q i n t + rest a q i θ n t := by
  unfold rest
  abel

theorem front_periodic (he : Expansion S a q θ) (hi : i ≤ n) (ht : t ∈ Icc 0 S) :
    SmoothPeriodic (front a q i n t) := by
  have h : front a q i n t = ∑ j ∈ Finset.range (i+1), a n j • q n j t := by
    funext x
    simp only [front,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h]
  exact GlobalEnergy.sum_reg fun j hj => GlobalEnergy.smul_reg
    (he.1 n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) t ht) _

theorem rest_periodic (he : Expansion S a q θ) (hi : i ≤ n) (ht : t ∈ Icc 0 S)
    (hθ : SmoothPeriodic (θ n t)) : SmoothPeriodic (rest a q i θ n t) := by
  have hf := front_periodic he hi ht
  exact ⟨hθ.1.sub hf.1,fun x k => congrArg₂ (· - ·) (hθ.2 x k) (hf.2 x k)⟩

theorem rest_zero (he : Expansion S a q θ) (hi : i ≤ n) (ht : t ∈ Icc 0 S)
    {x : Point} (h : ∀ k, i < k → k ≤ n → q n k t x = 0) :
    rest a q i θ n t x = 0 := by
  change θ n t x - front a q i n t x = 0
  rw [sub_eq_zero,he.2 n t ht x,front]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))
  intro k hk hk'
  rw [Finset.mem_range] at hk
  rw [Finset.mem_range] at hk'
  rw [h k (by omega) (by omega),mul_zero]

theorem front_active (he : Expansion S a q θ) (hi : i ≤ n) (ht : t ∈ Icc 0 S)
    {x : Point} (h : fderiv ℝ (front a q i n t) x ≠ 0) :
    ∃ j ≤ i, fderiv ℝ (q n j t) x ≠ 0 := by
  by_contra! hz
  have hd (j : ℕ) (hj : j ∈ Finset.range (i+1)) : DifferentiableAt ℝ (q n j t) x :=
    (he.1 n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) t ht).1.differentiable
      (by simp) x
  have hf : ∀ j ∈ Finset.range (i+1), DifferentiableAt ℝ (a n j • q n j t) x :=
    fun j hj => (hd j hj).const_smul _
  apply h
  change fderiv ℝ (fun y => ∑ j ∈ Finset.range (i+1), (a n j • q n j t) y) x = _
  rw [fderiv_fun_sum hf]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [fderiv_const_smul (hd j hj),hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    smul_zero]

theorem Separation.split (hs : Separation S q) (he : Expansion S a q θ) (i : ℕ) :
    ∃ r > 0, r ≤ 1/100 ∧ ∀ n ≥ i, ∀ t ∈ Icc 0 S, ∀ x,
      fderiv ℝ (front a q i n t) x ≠ 0 →
        ∀ y ∈ closedBall x (4*r), rest a q i θ n t y = 0 := by
  obtain ⟨r,hp,hr,h⟩ := hs i
  refine ⟨r,hp,hr,?_⟩
  intro n hi t ht x hx y hy
  obtain ⟨j,hj,hz⟩ := front_active he hi ht hx
  exact rest_zero he hi ht (h n hi t ht x j hj hz y hy)

theorem front_diff (he : Expansion S a q θ) (hi : i ≤ n)
    (ht : t ∈ Icc 0 S) (w : List Bool) :
    differential w (front a q i n t) =
      fun x => ∑ j ∈ Finset.range (i+1), a n j * differential w (q n j t) x :=
  StripLimit.differential_sum _ (a n) (fun j => q n j t)
    (fun j hj => he.1 n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) t ht) w

end GsqgSingular.OffCenter
