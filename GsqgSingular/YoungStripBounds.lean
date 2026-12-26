/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripTaylor
public import GsqgSingular.PeriodicYoungSup
public import GsqgSingular.Horizontal.LatticeInput

@[expose] public section

/-!
# From tube suprema to the lattice jet norm

The coefficient of each Taylor degree has one full path norm. The
estimates are uniform in the denominator of the lattice and retain the
time supremum inside the sum.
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
open PeriodicYoung (values peak series)
open scoped Topology

variable {S R l b α δ ε B : ℝ} {m n : ℕ} {G : Grid}
    {W : Weights (Icc (0:ℝ) S)} {F : PeriodicYoung.Family}

structure Plan (α δ ε l b : ℝ) (G : Grid) (W : Weights (Icc (0:ℝ) S)) : Prop where
  lower : 1 < α
  upper : α < 2
  positive : 0 < δ
  unit : δ ≤ 1
  scale : δ * G.N = l
  cap : l ≤ b
  time : 0 ≤ S
  thickness : 0 < ε
  thin : ε ≤ 1/10
  allowance : ∀ t, W.w t = 1
  speed : ∀ t, W.ω t = l
  radius : ∀ t, W.ρ t ≤ l/16

def Bounded (S l : ℝ) (m N : ℕ) (F : PeriodicYoung.Family) (B : ℝ) : Prop :=
  (∀ j, BddAbove (values S F j)) ∧ Summable (series m N l S F) ∧
    (∑' j, series m N l S F j) ≤ B

namespace Bounded

variable {N : ℕ} (h : Bounded S l m N F B)

include h
theorem point {t : ℝ} (ht : t ∈ Icc 0 S) (j : ℤ)
    {z : ℂ} (hz : z ∈ PeriodicYoung.target) :
    ‖F t j z‖ ≤ peak S F j :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_csSup (h.1 j) ⟨t,ht,z,hz,rfl⟩)

theorem nonneg (hS : 0 ≤ S) (j : ℤ) : 0 ≤ peak S F j := by
  have hm := PeriodicYoung.target_real (s := 1) (by norm_num) (by norm_num)
  exact (norm_nonneg _).trans (h.point ⟨le_rfl,hS⟩ j hm)

theorem series_nonneg (hS : 0 ≤ S) (j : ℤ) : 0 ≤ series m N l S F j :=
  mul_nonneg (by unfold PeriodicYoung.weight; positivity) (h.nonneg hS j)

theorem peak_le (hl : 0 ≤ l) (hS : 0 ≤ S) (j : ℤ) : peak S F j ≤ B := by
  have hw : 1 ≤ PeriodicYoung.weight m N l j := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
      (Real.one_le_exp (by positivity))
  exact (le_mul_of_one_le_left (h.nonneg hS j) hw).trans
    ((h.2.1.le_tsum j (fun i _ => h.series_nonneg hS i)).trans h.2.2)

theorem cost_nonneg (hS : 0 ≤ S) : 0 ≤ B :=
  (tsum_nonneg (h.series_nonneg hS)).trans h.2.2

end Bounded

def latticeCost (b : ℝ) (m : ℕ) := (1+|b|)^m * jetCost m

theorem latticeCost_pos (b : ℝ) (m : ℕ) : 0 < latticeCost b m :=
  mul_pos (by positivity) (jetCost_pos _)

namespace Plan

variable (P : Plan α δ ε l b G W)

include P
theorem speed_pos : 0 < l :=
  P.scale ▸ mul_pos P.positive (Nat.cast_pos.mpr G.positive)

theorem fits : ∀ t, W.w t ≤ 1 := fun t => (P.allowance t).le

theorem cost (k : ℝ) : Horizontal.P l k ≤ (1+|b|) * (1+|k|) := by
  unfold Horizontal.P
  have hl := P.cap.trans (le_abs_self b)
  linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg k),abs_nonneg k,abs_nonneg b]

theorem weight_le (j : ℤ) (u : C(Icc (0:ℝ) S, Jet (domain ε) m))
    (hB : 0 ≤ B) (hu : ∀ t, ‖u t‖ ≤ jetCost m * 16^n * B) :
    weight W ∞ (G.freq j) u ≤
      latticeCost b m * 16^n * (PeriodicYoung.weight m G.N l j * B) := by
  have hcost := latticeCost_pos b m
  have wnn : 0 ≤ PeriodicYoung.weight m G.N l j := by unfold PeriodicYoung.weight; positivity
  refine (atFreq W ∞ (G.freq j)).envelope_le _ _ (by positivity) fun t => ?_
  rw [factor_eq,height_top,P.allowance,div_one]
  change Real.exp (W.ρ t * |G.freq j|) * A (W.ω t) (G.freq j) (u t) ≤ _
  have hk := P.speed_pos
  rw [P.speed]
  refine (mul_le_mul
    (Real.exp_monotone (mul_le_mul_of_nonneg_right (P.radius t) (abs_nonneg _)))
    ((A_le hk.le _ _).trans (mul_le_mul
      (pow_le_pow_left₀ (P_nonneg hk.le _) (P.cost _) m) (hu t) (norm_nonneg _)
      (by positivity))) (A_nonneg hk.le _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow]
  unfold latticeCost PeriodicYoung.weight Grid.freq
  ring

theorem weight_series (h : Bounded S l m G.N F B)
    (u : ℤ → C(Icc (0:ℝ) S, Jet (domain ε) m))
    (hu : ∀ j t, ‖u j t‖ ≤ jetCost m * 16^n * peak S F j) :
    Capped.Finite G ∞ W u ∧
      (∑' j, weight W ∞ (G.freq j) (u j)) ≤ latticeCost b m * 16^n * B := by
  have hw (j : ℤ) :
      weight W ∞ (G.freq j) (u j) ≤ latticeCost b m * 16^n * series m G.N l S F j :=
    P.weight_le j _ (h.nonneg P.time j) (hu j)
  have hs := h.2.1.mul_left (latticeCost b m * 16^n)
  have hi := Summable.of_nonneg_of_le (fun j => weight_nonneg W ∞ (G.freq j) (u j)) hw hs
  refine ⟨hi,(hi.tsum_le_tsum hw hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2.2 (mul_nonneg (latticeCost_pos b m).le (by positivity))

/-- Time continuity takes place in the entire vertical jet, including
the boundary derivatives of both closed bands. -/
theorem jet_continuous (hf : ∀ t : Icc (0:ℝ) S, ∀ j, Holomorphic (F t j))
    (hc : ∀ t : Icc (0:ℝ) S, ∀ d : ℝ, 0 < d → ∀ᶠ u : Icc 0 S in 𝓝 t,
      Bounded 0 l m G.N (fun _ => F u - F t) d)
    (n : ℕ) (j : ℤ) : Continuous (fun t => jet P.thin (hf t j) m n) := by
  have hh := jetCost_pos m
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff']
  intro d hd
  let a := d/2 / (jetCost m * 16^n)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [hc t a ha] with u hu
  rw [dist_eq_norm,jet_sub]
  have hm := hu.nonneg le_rfl j
  refine (jet_bound P.thin _ hm
    (fun z hz => hu.point (t := 0) ⟨le_rfl,le_rfl⟩ j hz) m n).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (hu.peak_le P.speed_pos.le le_rfl j)
    (by positivity : 0 ≤ jetCost m * 16^n)).trans_lt ?_
  unfold a
  rw [mul_div_cancel₀ _ (by positivity)]
  exact half_lt_self hd

end Plan
end GsqgSingular.YoungStrip
