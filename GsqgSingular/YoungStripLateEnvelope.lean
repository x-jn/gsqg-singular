/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripTaylor
public import GsqgSingular.Horizontal.LatticeInput

@[expose] public section

/-!
# Path-valued Taylor rows for moving scales and arbitrary frequency caps

A continuously varying family of holomorphic modes is measured with
the horizontal weights at the very same time. The graph amplitude is
handled separately by a clock multiplier.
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
open scoped Topology

namespace Late

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {ε : ℝ} {m : ℕ}

abbrev Family (T : Type*) := T → ℤ → ℂ → ℂ

def price (G : Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ) (t : T) (j : ℤ) :=
  Real.exp (W.ρ t * height K (G.freq j)) * P (W.ω t) (G.freq j) ^ m

omit [CompactSpace T] in
theorem one_le_price (G : Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ) (t : T) (j : ℤ) :
    1 ≤ price G K W m t j :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp
    (mul_nonneg (W.ρ_nonneg t) (height_nonneg _ _)))
    (one_le_pow₀ (one_le_P (W.ω_pos t).le _))

/-- The quantitative hypothesis on a family of holomorphic Fourier
coefficients. Its instance on the compact potential is proved below. -/
structure Bound (G : Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (F : Family T) (A : ℤ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ A j
  finite : Summable A
  estimate : ∀ t j z, z ∈ PeriodicYoung.target → price G K W m t j * ‖F t j z‖ ≤ A j

/-- Admissible input to the analytic substitution operator. -/
structure Input (G : Grid) (K : ℝ≥0∞) (W : Weights T) (ε : ℝ) (m : ℕ)
    (F : Family T) (A : ℤ → ℝ) : Prop extends Bound G K W m F A where
  lower : 0 < ε
  upper : ε ≤ 1/10
  unit : ∀ t, W.w t = 1
  analytic : ∀ t j, Holomorphic (F t j)
  temporal : ∀ t j, ∀ d : ℝ, 0 < d → ∀ᶠ t' in 𝓝 t, ∀ z ∈ PeriodicYoung.target,
    ‖F t' j z - F t j z‖ ≤ d

variable {F H : Family T} {A B D : ℤ → ℝ}

namespace Bound

variable (h : Bound G K W m F A)

include h
omit [CompactSpace T] in
theorem point (t : T) (j : ℤ) {z : ℂ} (hz : z ∈ PeriodicYoung.target) :
    ‖F t j z‖ ≤ A j :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_price G K W m t j)).trans (h.estimate _ _ _ hz)

omit [CompactSpace T] in
theorem jet_le (he : ε ≤ 1/10) (t : T) (j : ℤ) (hf : Holomorphic (F t j)) (n : ℕ) :
    price G K W m t j * ‖jet he hf m n‖ ≤ jetCost m * 16^n * A j := by
  have hp := zero_lt_one.trans_le (one_le_price G K W m t j)
  have he' (z : ℂ) (hz : z ∈ PeriodicYoung.target) : ‖F t j z‖ ≤ A j / price G K W m t j :=
    (le_div_iff₀' hp).mpr (h.estimate t j z hz)
  refine (mul_le_mul_of_nonneg_left (jet_bound he hf (div_nonneg (h.nonneg j) hp.le)
    he' m n) hp.le).trans_eq ?_
  rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']

theorem weight_le (hw : ∀ t, W.w t = 1)
    (j : ℤ) (v : C(T, Jet (domain ε) m)) (n : ℕ)
    (hv : ∀ t, price G K W m t j * ‖v t‖ ≤ jetCost m * 16^n * A j) :
    weight W K (G.freq j) v ≤ jetCost m * 16^n * A j := by
  have hc := jetCost_pos m
  have ha := h.nonneg j
  refine (atFreq W K (G.freq j)).envelope_le _ _ (by positivity) fun t => ?_
  rw [factor_eq, hw, div_one]
  change Real.exp (W.ρ t * height K (G.freq j)) * Horizontal.A (W.ω t) (G.freq j) (v t) ≤ _
  refine (mul_le_mul_of_nonneg_left (A_le (W.ω_pos t).le _ _) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact hv t

theorem path_le (hw : ∀ t, W.w t = 1)
    (v : ℤ → C(T, Jet (domain ε) m)) (n : ℕ)
    (hv : ∀ j t, price G K W m t j * ‖v j t‖ ≤ jetCost m * 16^n * A j) :
    Capped.Finite G K W v ∧
      (∑' j, weight W K (G.freq j) (v j)) ≤ jetCost m * 16^n * ∑' j, A j := by
  have hu := h.finite.mul_left (jetCost m * 16^n)
  have hd (j : ℤ) := h.weight_le hw j (v j) n (hv j)
  have hs := Summable.of_nonneg_of_le (fun j => weight_nonneg W K (G.freq j) (v j)) hd hu
  refine ⟨hs,(hs.tsum_le_tsum hd hu).trans_eq ?_⟩
  rw [tsum_mul_left]

end Bound

namespace Input

variable (h : Input G K W ε m F A)

include h
omit [CompactSpace T] in
theorem regular (n : ℕ) (j : ℤ) :
    Continuous (fun t => jet h.upper (h.analytic t j) m n) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff']
  intro d hd
  have hc := jetCost_pos m
  let a := d/2 / (jetCost m * 16^n)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [h.temporal t j a ha] with u hu
  rw [dist_eq_norm,jet_sub]
  refine (jet_bound h.upper _ ha.le (fun z hz => hu z hz) m n).trans_lt ?_
  unfold a
  rw [mul_div_cancel₀ _ (by positivity)]
  exact half_lt_self hd

def entry (n : ℕ) (j : ℤ) : C(T, Jet (domain ε) m) :=
  ⟨_,h.regular n j⟩

theorem finite_entry (n : ℕ) :
    Capped.Finite G K W (h.entry n) ∧
      (∑' j, weight W K (G.freq j) (h.entry n j)) ≤ jetCost m * 16^n * ∑' j, A j :=
  h.toBound.path_le h.unit (h.entry n) n (fun j t => h.toBound.jet_le h.upper t j (h.analytic t j) n)

def row (n : ℕ) : Space G K W (domain ε) m := (h.finite_entry n).1.toSpace

theorem row_bound (n : ℕ) : ‖h.row n‖ ≤ (jetCost m * ∑' j, A j) * 16^n := by
  rw [row, Capped.Finite.norm,mul_right_comm (jetCost m)]
  exact (h.finite_entry n).2

theorem row_coeff (n : ℕ) (j : ℤ) (t : T) :
    coeff (h.row n) j t = jet h.upper (h.analytic t j) m n := by
  rw [row,Capped.Finite.coefficient]
  rfl

theorem row_sub (h' : Input G K W ε m H B) (hd : Bound G K W m (F-H) D) (n : ℕ) :
    ‖h.row n - h'.row n‖ ≤ (jetCost m * ∑' j, D j) * 16^n := by
  rw [← (hasSum_weight _).tsum_eq,mul_right_comm (jetCost m)]
  refine (hd.path_le h.unit _ n ?_).2
  intro j t
  rw [coeff_sub,sub_apply,row_coeff,row_coeff,jet_sub]
  exact hd.jet_le h.upper t j ((h.analytic t j).sub (h'.analytic t j)) n

end Input
end Late
end GsqgSingular.YoungStrip
