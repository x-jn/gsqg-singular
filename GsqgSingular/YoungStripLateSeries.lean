/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLatePower
public import GsqgSingular.YoungStripLateEnvelope
public import GsqgSingular.YoungStripInversion

@[expose] public section

/-!
# Analytic substitution with weighted and unweighted difference bounds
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
namespace Late

def degreeCost (m : ℕ) := (m+1 : ℝ) * jetCost m

def sizeCost (m : ℕ) := Series.majorant m (degreeCost m) 16 (1/32)

def changeCost (m : ℕ) := Series.majorant (m+1) (degreeCost m * 2^m * 16) 16 (1/32)

def constant (m : ℕ) := max 1 (max (sizeCost m) (changeCost m))

theorem constant_pos (m : ℕ) : 0 < constant m :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem size_le_constant (m : ℕ) : sizeCost m ≤ constant m :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem change_le_constant (m : ℕ) : changeCost m ≤ constant m :=
  (le_max_right _ _).trans (le_max_right _ _)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T}
    {ε : ℝ} {m : ℕ} {F H : Family T} {A B D : ℤ → ℝ}

namespace Input

variable (h : Input G K W ε m F A)
    {u v : Space G K W (domain ε) m}

include h
omit [CompactSpace T] in
theorem fits : ∀ t, W.w t ≤ 1 := fun t => (h.unit t).le

def expansion := Powers.series (domain_geometry h.lower h.upper).1
  (domain_geometry h.lower h.upper).2 h.fits h.row

def compose := h.expansion.sum

theorem expansion_bound : Series.Bound h.expansion m (degreeCost m * ∑' j, A j) 16 := by
  rw [degreeCost,mul_assoc]
  exact Powers.bound _ _ h.fits (by norm_num)
    (mul_nonneg (jetCost_pos _).le (tsum_nonneg h.nonneg)) h.row_bound

theorem expansion_sub (h' : Input G K W ε m H B) (hd : Bound G K W m (F-H) D) :
    Series.Bound (h.expansion - h'.expansion) m (degreeCost m * ∑' j, D j) 16 := by
  rw [expansion,expansion,← Powers.sub,degreeCost,mul_assoc]
  exact Powers.bound _ _ h.fits (by norm_num)
    (mul_nonneg (jetCost_pos _).le (tsum_nonneg hd.nonneg)) (h.row_sub h' hd)

theorem analyticAt (hu : ‖u‖ ≤ 1/32) :
    AnalyticAt ℂ h.compose u := h.expansion_bound.analytic (by linarith)

theorem compose_sum (hu : ‖u‖ ≤ 1/32) :
    HasSum (fun n => h.expansion n (fun _ => u)) (h.compose u) :=
  h.expansion.hasSum (x := u) (by simpa using h.expansion_bound.in_radius (x := u) (by linarith))

theorem size (hu : ‖u‖ ≤ 1/32) : ‖h.compose u‖ ≤ constant m * ∑' j, A j := by
  refine (h.expansion_bound.sum_le (by norm_num) hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (size_le_constant m) (tsum_nonneg h.nonneg))
  unfold sizeCost Series.majorant
  rw [← tsum_mul_right]
  exact le_of_eq (tsum_congr fun _ => by ring)

theorem weighted (σ : C(T,ℂ)) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    let M := (clock G K W (domain ε) m σ).map
    ‖M (h.compose u - h.compose v)‖ ≤ constant m * (∑' j, A j) * ‖M (u-v)‖ := by
  refine (Powers.weighted _ _ h.fits h.expansion_bound σ (by norm_num) hu hv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (change_le_constant m) (tsum_nonneg h.nonneg))
  unfold changeCost Series.majorant
  rw [← tsum_mul_right]
  exact le_of_eq (tsum_congr fun _ => by ring)

theorem lipschitz (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    ‖h.compose u - h.compose v‖ ≤ constant m * (∑' j, A j) * ‖u-v‖ := by
  have he (w : Space G K W (domain ε) m) : (clock G K W (domain ε) m 1).map w = w := by
    refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [clock_coeff,one_apply,one_smul]
  simpa only [he] using h.weighted 1 hu hv

theorem param (h' : Input G K W ε m H B) (hd : Bound G K W m (F-H) D)
    (hu : ‖u‖ ≤ 1/32) :
    ‖h.compose u - h'.compose u‖ ≤ constant m * ∑' j, D j := by
  let p := h.expansion - h'.expansion
  have hp := h.expansion_sub h' hd
  have he : p.sum u = h.compose u - h'.compose u := by
    have hs := p.hasSum (x := u) (by simpa [p] using hp.in_radius (x := u) (by linarith))
    exact hs.unique ((h.compose_sum hu).sub (h'.compose_sum hu))
  rw [← he]
  refine (hp.sum_le (by norm_num) hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (size_le_constant m) (tsum_nonneg hd.nonneg))
  unfold sizeCost Series.majorant
  rw [← tsum_mul_right]
  exact le_of_eq (tsum_congr fun _ => by ring)

theorem eval_sum (hu : ‖u‖ ≤ 1/32) (x : ℝ) (t : T) (y : domain ε) :
    HasSum (fun n => eval G K W m x t y (h.row n) * eval G K W m x t y u ^ n)
      (eval G K W m x t y (h.compose u)) :=
  Powers.evaluated _ _ h.fits h.expansion_bound (by linarith) x t y

theorem row_sum (n : ℕ) (t : T) (x : ℝ) (y : domain ε) :
    HasSum (fun j => phase G j x * vertical n 0 (F t j) y)
      (eval G K W m x t y (h.row n)) := by
  refine (eval_hasSum _ _ _ _).congr_fun ?_
  intro j
  rw [atom,h.row_coeff]
  rfl

omit [CompactSpace T] in
theorem summable_diagonal (t : T) (x : ℝ) (y : domain ε)
    {w : ℂ} (hw : ‖w‖ ≤ 1/32) :
    Summable (fun q : ℕ × ℤ => phase G q.2 x * vertical q.1 0 (F t q.2) y * w^q.1) := by
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ 16*‖w‖ by positivity) (by linarith)).summable
  refine Summable.of_norm_bounded
    (hg.mul_of_nonneg h.finite (fun _ => by dsimp; positivity) h.nonneg) ?_
  rintro ⟨n,j⟩
  have hh := vertical_bound h.upper y.property (h.analytic t j) (h.nonneg j)
    (fun _ hz => h.toBound.point t j hz) n 0
  simp only [norm_mul,phase_norm,one_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg _) n)).trans_eq ?_
  rw [mul_pow]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one]
  ring

theorem eval_compose (hu : ‖u‖ ≤ 1/32) (t : T) (x : ℝ) (y : domain ε) :
    eval G K W m x t y (h.compose u) =
      ∑' j, phase G j x * F t j ((y.val:ℂ) + eval G K W m x t y u) := by
  let v := eval G K W m x t y u
  have hv : ‖v‖ ≤ 1/32 := (eval_le _ _ _ _).trans
    (by rw [h.unit,one_mul]; exact hu)
  let a := fun n j => phase G j x * vertical n 0 (F t j) y * v^n
  have hs : Summable (Function.uncurry a) := h.summable_diagonal t x y hv
  have h₁ (n : ℕ) : ∑' j, a n j = eval G K W m x t y (h.row n) * v^n :=
    ((h.row_sum n t x y).mul_right (v^n)).tsum_eq
  have h₂ (j : ℤ) : ∑' n, a n j = phase G j x * F t j ((y.val:ℂ) + v) := by
    refine HasSum.tsum_eq
      (((hasSum_vertical h.upper y.property (h.analytic t j) hv).mul_left
        (phase G j x)).congr_fun ?_)
    intro n
    simp only [a,mul_assoc]
  rw [← (h.eval_sum hu x t y).tsum_eq]
  exact (tsum_congr (fun n => (h₁ n).symm)).trans
    (hs.tsum_comm.symm.trans (tsum_congr h₂))

end Input
end Late
end GsqgSingular.YoungStrip
