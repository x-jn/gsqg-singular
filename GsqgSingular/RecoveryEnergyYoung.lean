/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyCosts
public import GsqgSingular.RecoveryEnergyDrift
public import GsqgSingular.CausalObservedTail
public import GsqgSingular.TrialWidths

@[expose] public section

/-!
# The compact velocity of the remaining younger layers

The compact part is the true full younger velocity minus its exterior
correction. The last layer has no younger velocity.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open MovingFrame PV PV.Convolution Real

variable {α b c C c' C' S t first B P D M d k p η : ℝ} {Ω : ℕ → Window}
  {n i : ℕ} {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}

theorem compact_estimate (hα : 1 < α) (hu : α < 2) :
    ∃ M > 0, ∀ {δ d ν E : ℝ} {e : Point} {f : Field},
      0 < δ → 1 ≤ d → dot e e = 1 → SmoothPeriodic f →
      (∀ x, δ ^ (-α) * |f x| ≤ ν) → (∀ x, radius (Synthesis.velocity α f x) ≤ δ*E) →
      ∀ x, ‖δ ^ (-α) • squareVelocity α d (ContinuousLinearMap.id ℝ Point)
        (GlobalEnergy.frame δ (rotation e) f) x‖ ≤ 2*(E + M*ν) := by
  obtain ⟨A,hA,h⟩ := exterior_scaled hα 0
  refine ⟨A,hA,?_⟩
  intro δ d ν E e f hδ hd he hf h₀ h₁ x
  have hd' := zero_lt_one.trans_le hd
  have hh (x : Point) : |f x| ≤ ν * δ^α := by
    have hx := h₀ x
    rw [Real.rpow_neg hδ.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hδ _),mul_comm] at hx
    exact hx
  have hν : 0 ≤ ν := (mul_nonneg (Real.rpow_nonneg hδ.le _) (abs_nonneg _)).trans (h₀ 0)
  let z := (δ • rotation e : Mat) x
  let q := exteriorVelocity α (δ*d) (transpose e) f
  have hq (i : Bool) : |component i (q z)| ≤ δ*(A*ν) := by
    have he' := h δ hδ d hd' _ (OldField.radius_transpose he) f
      hf.1.continuous.measurable ν hh i z
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,zero_sub,Real.rpow_neg_one,sub_zero,
      Real.norm_eq_abs] at he'
    exact (inv_mul_le_iff₀ hδ).mp (he'.trans (mul_le_of_le_one_right
      (mul_nonneg hA.le hν) (Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith))))
  have hq' : ‖q z‖ ≤ δ*(A*ν) := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨hq false,hq true⟩
  let K := squareVelocity α (δ*d) (transpose e) f
  have hK : ‖K z‖ ≤ δ*(E + A*ν) := by
    have hh' : Synthesis.velocity α f - K = q :=
      (exteriorVelocity_eq hα hu (mul_pos hδ hd') (OldField.radius_transpose he) hf).symm
    have hk : K z = Synthesis.velocity α f z - q z := by
      rw [← hh',Pi.sub_apply,sub_sub_cancel]
    rw [hk,mul_add]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_le_radius _).trans (h₁ _)) hq')
  have hs := congrFun (OldField.scaled_square hα hu hδ hd' he (hf.1.of_le (by simp))) x
  refine (congrArg norm hs.symm).trans_le ?_
  change ‖OldField.scaled δ e 0 K x‖ ≤ 2*(E + A*ν)
  rw [OldField.scaled,matrix_zero_apply,sub_zero,OldField.mat_smul_apply,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ]
  exact ((norm_le_radius _).trans ((OldField.radius_transpose he _).le.trans
    (radius_le_twice _))).trans ((mul_le_mul_of_nonneg_left hK zero_le_two).trans_eq (by ring))


theorem tiny_exponential (hM : 0 < M) (hk : 0 < k) (hp : 0 < p) :
    ∀ᶠ b : ℝ in atTop, ∀ i,
      M * Real.exp (-k * L b (i+1)^p) ≤ tiny b i / 2 := by
  filter_upwards [uniform_log_cost hp hp hk (log (2*M)) 0 2 0] with b h
  intro i
  have hq := Q_pos b (i+1)
  have hh := h (i+1)
  rw [tiny,← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul hM.ne' (exp_pos _).ne',log_exp,log_div (by positivity) (by norm_num),
    log_inv,log_pow,log_Q]
  rw [log_mul (by norm_num) hM.ne'] at hh
  push_cast
  linarith only [hh]

theorem tiny_young (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hD : 0 ≤ D) (C C' P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c' S : ℝ} {n : ℕ} {Ω : ℕ → Window}
      (B : ℝ) (z : Trials Ω α b first c C) (y : ℕ → Stage b),
      0 < first → L b 0 ^ (-P) ≤ first ^ α →
      Growth b c' C' n (lengths y) → S ≤ T b → Matched n z y →
      (∀ t ∈ Icc 0 S, ∀ j ≤ n, GlobalEnergy.SupBound (span y first t j) 4
        (strip hα hu.le B (T_pos b) n z j t) (Q b j^D)) →
      ∀ i, i+1 ≤ n → ∀ t ∈ Icc 0 S, ∀ x : Point,
        ‖youngForce hα hu B n z y i t x‖ ≤ 2 * tiny b i := by
  obtain ⟨M,hM,hK⟩ := compact_estimate hα hu
  let k := α*c/4
  have hk : 0 < k := by unfold k; have := zero_lt_one.trans hα; positivity
  have hk' : k < α*c/2 := by unfold k at hk ⊢; linarith only [hk]
  filter_upwards [TrialWidths.eventually_normalized hα hu.le hc hk' C P,
    Causal.Observed.younger_speed hα hu hD C' (P/α),tiny_exponential hM hk one_pos,
    tiny_exponential one_pos (by norm_num : (0:ℝ) < 7/10) (by norm_num : (0:ℝ) < 9/10)]
    with b hnorm hvel hmass hspeed
  intro first c' S n Ω B z y hf hfloor hg hS ha hj i hi t ht x
  have ht' := Icc_subset_Icc_right hS ht
  have he := hnorm first hf hfloor Ω z B n (lengths y) hg ha (i+1) hi ⟨t,ht'⟩
  have hh := hvel B z (TrialWidths.first_floor (zero_lt_one.trans hα) hf hfloor) hg hS ha hj
  let E := Real.exp (-(7/10) * L b (i+1)^(9/10:ℝ))
  have hu' (z' : Point) : radius (Synthesis.velocity α (TrialYoung.younger hα hu.le B n z
      (i+1) t) z') ≤ span y first t (i+1) * E := by
    rcases hi.eq_or_lt with hj'|hj'
    · subst n
      rw [TrialWidths.younger_last,Pi.zero_apply,GlobalEnergy.velocity_zero hu.le,
        Pi.zero_apply,show radius 0 = 0 by simp [radius,sqLen]]
      exact mul_nonneg (hg.width hf le_rfl ht').le (exp_pos _).le
    · rw [Causal.Observed.younger_velocity hα hu.le B z hi ht']
      exact (hh (i+1) hj' t ht z').1.trans (hh (i+1) hj' t ht z').2
  have htiny := hK ((y i).F.δ_pos (w_pos b i) ht') (cutoff_one hα hu b i)
    ((y i).F.unit _ ht') (younger_regular hα hu.le B n z (i+1) ht') he hu' x
  have hE : E ≤ tiny b i / 2 := by simpa [E] using hspeed i
  have hM' : M * exp (-k * L b (i+1)) ≤ tiny b i / 2 := by simpa using hmass i
  exact htiny.trans (by linarith only [hE,hM'])

end Geometry
end GsqgSingular.RecoveryEnergy
