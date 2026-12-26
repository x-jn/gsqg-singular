/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripSeries
public import GsqgSingular.YoungStripInversion
public import GsqgSingular.PeriodicYoung

@[expose] public section

/-!
# Identification with the actual scaled exterior field

Both sums are absolutely convergent before their order is exchanged.
Evenness is propagated for complex paths as well as for real paths.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open PeriodicYoung (Controlled modes peak series)
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X]
    {S R l b α δ ε B : ℝ} {m : ℕ} {G : Grid}
    {W : Weights (Icc (0:ℝ) S)} {f : X → Path}

theorem Bounded.peak_summable {N : ℕ} {F : PeriodicYoung.Family}
    (h : Bounded S l m N F B) (hl : 0 ≤ l) (hS : 0 ≤ S) :
    Summable (peak S F) := by
  refine Summable.of_nonneg_of_le (h.nonneg hS) (fun j => ?_) h.2.1
  have hw : 1 ≤ PeriodicYoung.weight m N l j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
      (Real.one_le_exp (by positivity))
  exact le_mul_of_one_le_left (h.nonneg hS j) hw

namespace Plan

variable (P : Plan α δ ε l b G W) (H : Controlled α δ S l R m G.N f)
    {u : Lattice G W ε m} {w : ℂ}

include P H
theorem row_sum (z : X) (n : ℕ) (t : Icc (0:ℝ) S) (x : ℝ) (y : domain ε) :
    HasSum (fun j => phase G j x * vertical n 0 (modes α δ (f z) t j) y)
      (eval G ∞ W m x t y (P.row H z n)) := by
  refine (eval_hasSum _ _ _ _).congr_fun ?_
  intro j
  rw [atom,P.row_value]

theorem summable_diagonal (z : X) (t : Icc (0:ℝ) S) (x : ℝ) (y : domain ε)
    (hw : ‖w‖ ≤ 1/32) :
    Summable (fun q : ℕ × ℤ =>
      phase G q.2 x * vertical q.1 0 (modes α δ (f z) t q.2) y * w^q.1) := by
  have h : Bounded S l m G.N (modes α δ (f z)) (Real.exp (-R/2)) := (H.2.2 z).2
  have hp := h.peak_summable P.speed_pos.le P.time
  have hg := (hasSum_geometric_of_lt_one
    (show 0 ≤ 16 * ‖w‖ by positivity) (by linarith)).summable
  refine Summable.of_norm_bounded
    (hg.mul_of_nonneg hp (fun _ => by dsimp; positivity) (h.nonneg P.time)) ?_
  rintro ⟨n,j⟩
  have hh := vertical_bound P.thin y.property (P.mode_regular H z t j) (h.nonneg P.time j)
    (fun _ hz => h.point t.property j hz) n 0
  simp only [norm_mul,phase_norm,one_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg _) n)).trans_eq ?_
  rw [mul_pow]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one]
  ring

theorem eval_compose (z : X) (hu : ‖u‖ ≤ 1/32)
    (t : Icc (0:ℝ) S) (x : ℝ) (y : domain ε) :
    eval G ∞ W m x t y (P.compose H z u) =
      ∑' j, phase G j x * modes α δ (f z) t j ((y.val:ℂ) + eval G ∞ W m x t y u) := by
  let v := eval G ∞ W m x t y u
  have hv : ‖v‖ ≤ 1/32 := (eval_le _ _ _ _).trans
    (by rw [P.allowance,one_mul]; exact hu)
  let a := fun n j => phase G j x * vertical n 0 (modes α δ (f z) t j) y * v^n
  have hs : Summable (Function.uncurry a) := P.summable_diagonal H z t x y hv
  have h₁ (n : ℕ) : ∑' j, a n j = eval G ∞ W m x t y (P.row H z n) * v^n :=
    ((P.row_sum H z n t x y).mul_right (v^n)).tsum_eq
  have h₂ (j : ℤ) : ∑' n, a n j =
      phase G j x * modes α δ (f z) t j ((y.val:ℂ) + v) := by
    refine HasSum.tsum_eq
      (((hasSum_vertical P.thin y.property (P.mode_regular H z t j) hv).mul_left
        (phase G j x)).congr_fun ?_)
    intro n
    simp only [a,mul_assoc]
  rw [← (P.eval_sum H z hu x t y).tsum_eq]
  exact (tsum_congr (fun n => (h₁ n).symm)).trans
    (hs.tsum_comm.symm.trans (tsum_congr h₂))

theorem eval_even (z : X) (hu : ‖u‖ ≤ 1/32)
    (t : Icc (0:ℝ) S) (y : domain ε)
    (ho : ∀ j, atom u t (flip y) (-j) = -atom u t y j) (x : ℝ) :
    eval G ∞ W m (-x) t (flip y) (P.compose H z u) =
      eval G ∞ W m x t y (P.compose H z u) := by
  rw [P.eval_compose H z hu,P.eval_compose H z hu,← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j => ?_
  have he := (H.holomorphic P.lower P.upper P.positive P.unit z t.property j).2.1
  rw [Equiv.neg_apply,phase_flip,eval_odd u t y ho x]
  have hflip : (flip y).val = -y.val := rfl
  rw [hflip,Complex.ofReal_neg,← neg_add,he]

theorem eval_real (z : X) (hu : ‖u‖ ≤ 1/32)
    (t : Icc (0:ℝ) S) (x : ℝ) (y : domain ε)
    {v : ℝ} (he : eval G ∞ W m x t y u = (v:ℂ)) :
    eval G ∞ W m x t y (P.compose H z u) =
      (PeriodicYoung.potential α δ (f z t) (x/W.ω t,y.val+v):ℂ) := by
  have hv : ‖(v : ℂ)‖ ≤ 1/32 := by
    rw [← he]
    exact (eval_le _ _ _ _).trans (by rw [P.allowance,one_mul]; exact hu)
  have hy : ((y.val+v : ℝ) : ℂ) ∈ PeriodicYoung.target := by
    apply circle_inside P.thin y.property
    rw [mem_closedBall_iff_norm,Complex.ofReal_add,add_sub_cancel_left]
    linarith
  simp only [PeriodicYoung.target,mem_ofPred_eq,Complex.ofReal_re] at hy
  have h := H.inverse P.lower P.upper P.positive P.unit G.positive P.scale z t.property
    hy.1 hy.2.1 (x/W.ω t)
  rw [P.eval_compose H z hu,he,← Complex.ofReal_add,← h.tsum_eq]
  refine tsum_congr fun j => ?_
  have hl := P.speed_pos
  have hω : l * ((j:ℝ)/G.N) * (x/W.ω t) = G.freq j * x := by
    rw [P.speed,Grid.freq]
    field_simp
  rw [hω,mul_comm]
  rfl

end Plan
end GsqgSingular.YoungStrip
