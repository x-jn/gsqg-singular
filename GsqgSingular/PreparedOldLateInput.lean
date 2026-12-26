/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateEnvelope
public import GsqgSingular.PreparedOldStable

@[expose] public section

/-!
# Recentering the old potential before analytic composition

Subtract its exact value at Y = 0 in each horizontal mode. This costs
at most twice the uniform derivative bound on the complex disc. The
subtraction cancels in every graph difference, including mode zero.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
variable {T : Type*} {R : T → Input α C₀ l} {L U : T → ℝ}

def signal (C H : ℝ) (R : T → Input α C₀ l) (L U : T → ℝ) : Family T :=
  fun t j z => (U t:ℂ) * (coeff C H (L t) (R t) j z - coeff C H (L t) (R t) j 0)

def fee (lo : ℝ) (m : ℕ) := exp 1 * (1 + 1/lo)^m

theorem fee_pos (hlo : 0 < lo) (m : ℕ) : 0 < fee lo m := by
  unfold fee
  positivity

theorem disc_le {z : ℂ} (hz : z ∈ target) : ‖z‖ ≤ 2 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.2.1,hz.2.2])

theorem entire (t : T) (j : ℤ) : Differentiable ℂ (signal C H R L U t j) := by
  have h : ContDiff ℂ ∞ (coeff C H (L t) (R t) j) := sharpHat_entire ..
  exact (differentiable_const _).mul ((h.differentiable (by simp)).sub (differentiable_const _))

theorem recenter {f : ℂ → ℂ} {b : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ z, ‖z‖ ≤ 2 → ‖deriv f z‖ ≤ b) {z : ℂ} (hz : z ∈ target) :
    ‖f z - f 0‖ ≤ b * 2 := by
  have hp := (norm_nonneg _).trans (hb 0 (by simp))
  have hd := (convex_closedBall (0:ℂ) (2:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) (fun w hw => hb w (by simpa using hw))
    (Metric.mem_closedBall_self (by norm_num)) (show z ∈ Metric.closedBall (0:ℂ) 2 by
      simpa using disc_le hz)
  rw [sub_zero] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (disc_le hz) hp)

theorem signal_out (H : ℝ) (hΞ : 0 < cutoff α C C₀ l)
    (R : T → Input α C₀ l) (L U : T → ℝ) (t : T) (j : ℤ)
    (hj : 2 * cutoff α C C₀ l ≤ |L t * (grid H l).freq j|) :
    signal C H R L U t j = 0 := by
  have hh : coeff C H (L t) (R t) j = 0 :=
    grid_support (grid H l) _ hΞ _ _ _ hj
  funext z
  simp [signal,hh]

variable [TopologicalSpace T] {W : Weights T} {K : ℝ≥0∞}

theorem price_on (W : Weights T) (K : ℝ≥0∞) (G : Capped.Grid) {t : T}
    (hlo : 0 < lo) (hmin : lo ≤ L t) (homega : W.ω t ≤ 1)
    (hrho : W.ρ t ≤ L t) (m : ℕ) {j : ℤ} (hj : |L t * G.freq j| ≤ 1) :
    price G K W m t j ≤ fee lo m := by
  rw [abs_mul,abs_of_pos (hlo.trans_le hmin)] at hj
  have h₁ : W.ρ t * Capped.height K (G.freq j) ≤ 1 :=
    (mul_le_mul hrho (Capped.height_le _ _) (Capped.height_nonneg _ _)
      (hlo.trans_le hmin).le).trans hj
  have h₂ : W.ω t * |G.freq j| ≤ 1 / lo := by
    refine (mul_le_of_le_one_left (abs_nonneg _) homega).trans ?_
    rw [le_div_iff₀' hlo]
    exact (mul_le_mul_of_nonneg_right hmin (abs_nonneg _)).trans hj
  exact mul_le_mul (exp_monotone h₁)
    (pow_le_pow_left₀ (P_nonneg (W.ω_pos t).le _) (add_le_add_right h₂ 1) _)
    (pow_nonneg (P_nonneg (W.ω_pos t).le _) _) (exp_pos _).le

theorem signal_joint (ha : 1 < α) (hc : 1 ≤ C₀) (hb : 2 ≤ boxSize α l)
    (hR : Continuous R) (hL : Continuous L) (hU : Continuous U)
    {z : T → ℂ} (hz : Continuous z) (C H : ℝ) (j : ℤ) :
    Continuous fun t => signal C H R L U t j (z t) := by
  have h (w : T → ℂ) (hw : Continuous w) :
      Continuous fun t => coeff C H (L t) (R t) j (w t) := by
    simpa only [iteratedDeriv_zero] using coeff_continuous ha hc hb hR hL hw C H j 0
  exact (Complex.continuous_ofReal.comp hU).mul ((h _ hz).sub (h _ continuous_const))

theorem signal_temporal (ha : 1 < α) (hc : 1 ≤ C₀) (hb : 2 ≤ boxSize α l)
    (hR : Continuous R) (hL : Continuous L) (hU : Continuous U)
    (C H : ℝ) (t : T) (j : ℤ) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ t' in 𝓝 t, ∀ z ∈ target, ‖signal C H R L U t' j z - signal C H R L U t j z‖ ≤ d := by
  let _ : CompactSpace Disc := compact_disc
  have hc₁ : Continuous (fun x : T × Disc => signal C H R L U x.1 j x.2) :=
    signal_joint ha hc hb (hR.comp continuous_fst) (hL.comp continuous_fst)
      (hU.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd) C H j
  let u := ContinuousMap.curry (⟨_,hc₁⟩ : C(T × Disc,ℂ))
  have hd₁ : Continuous (fun s => dist (u s) (u t)) := u.continuous.dist continuous_const
  have hd₂ : ∀ᶠ s in 𝓝 t, dist (u s) (u t) < d :=
    hd₁.continuousAt.eventually (gt_mem_nhds (by simpa using hd))
  filter_upwards [hd₂] with s hs z hz
  rw [← dist_eq_norm_sub]
  exact (ContinuousMap.dist_apply_le_dist (f := u s) (g := u t) ⟨z,disc_le hz⟩).trans hs.le

def cost (lo A l : ℝ) (m : ℕ) := fee lo m * q l ^ A * 2

theorem cost_pos (hlo : 0 < lo) (A l : ℝ) (m : ℕ) : 0 < cost lo A l m :=
  mul_pos (mul_pos (fee_pos hlo m) (rpow_pos_of_pos (q_pos l) _)) zero_lt_two

def peak (C H : ℝ) (R : T → Input α C₀ l) (L : T → ℝ) :=
  gradientPeak (degree C l) (PacketBudget.cells H l) (cutoff α C C₀ l) L
    (fun t => data (R t))

def reserve (C H lo A : ℝ) (m : ℕ) (R : T → Input α C₀ l) (L : T → ℝ) (j : ℤ) :=
  cost lo A l m * peak C H R L j

theorem priced_mode (hlo : 0 < lo) (hΞ : 0 < cutoff α C C₀ l)
    (hcut : 2*cutoff α C C₀ l ≤ 1)
    (W : Weights T) (K : ℝ≥0∞) (R : T → Input α C₀ l) (t : T)
    (hL : lo ≤ L t) (hU : U t ∈ Icc (0:ℝ) (q l ^ A))
    (hω : W.ω t ≤ 1) (hρ : W.ρ t ≤ L t) (H : ℝ) (m : ℕ) (j : ℤ)
    (hd : ∀ z, ‖z‖ ≤ 2 → ‖deriv (coeff C H (L t) (R t) j) z‖ ≤ peak C H R L j)
    (z : ℂ) (hz : z ∈ target) :
    price (grid H l) K W m t j * ‖signal C H R L U t j z‖ ≤ reserve C H lo A m R L j := by
  have hp := (norm_nonneg _).trans (hd 0 (by simp))
  by_cases hj : 2 * cutoff α C C₀ l ≤ |L t * (grid H l).freq j|
  · rw [signal_out H hΞ R L U t j hj,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (cost_pos hlo A l m).le hp
  have h₁ := price_on W K (grid H l) hlo hL hω hρ m ((not_le.mp hj).le.trans hcut)
  have h₂ : ContDiff ℂ ∞ (coeff C H (L t) (R t) j) := sharpHat_entire ..
  have h₃ := recenter (h₂.differentiable (by simp)) hd hz
  unfold signal reserve cost
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hU.1,← mul_assoc]
  exact (mul_le_mul (mul_le_mul h₁ hU.2 hU.1 (fee_pos hlo m).le) h₃ (norm_nonneg _)
    (mul_nonneg (fee_pos hlo m).le (hU.1.trans hU.2))).trans_eq (by ring)

/-- All hypotheses are simultaneous and hold uniformly in the time window. -/
def Platform (α C C₀ H lo l : ℝ) : Prop :=
  1 < α ∧ 1 ≤ C₀ ∧ 0 < lo ∧ 2 ≤ boxSize α l ∧ 0 < cutoff α C C₀ l ∧
  2*cutoff α C C₀ l ≤ 1 ∧
  ∀ {T : Type} [Nonempty T] (R : T → Input α C₀ l) (L : T → ℝ),
    (∀ t, lo ≤ L t) → (∀ t, L t ≤ exp ((2*H+1)*l)) →
    Summable (peak C H R L) ∧ (∑' n, peak C H R L n) ≤ upperPower α C l ∧
      ∀ t j, ∀ z : ℂ, ‖z‖ ≤ 2 →
        ‖deriv (coeff C H (L t) (R t) j) z‖ ≤ peak C H R L j

theorem platform (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hc : 1 ≤ C₀) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, Platform α C C₀ H lo l := by
  filter_upwards [scale_choice ha hu hH hC (zero_lt_one.trans_le (const_ge hc)) 0,
    field0 ha hu hH hC hc hlo,eventually_ge_atTop 1] with l hs hf hl
  refine ⟨ha,hc,hlo,hs.1,hs.2.2.1.pos,hs.2.2.1.le,?_⟩
  intro Y hY P B hB hB'
  obtain ⟨hw,h₁,h₂⟩ := hf B (fun t => (div_le_self hlo.le (one_le_pow₀ hl)).trans (hB t)) hB' P
  exact ⟨hw,h₁,fun t j z hz => (le_add_of_nonneg_left
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans (h₂ t j z hz)⟩

namespace Platform
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {B : Y → Input α C₀ l} {a b : Y → ℝ}
    (p : Platform α C C₀ H lo l)
    (ha : ∀ t, lo ≤ a t) (ha' : ∀ t, a t ≤ exp ((2*H+1)*l))

include p
omit [TopologicalSpace Y] [CompactSpace Y] in
theorem reserve_sum (A : ℝ) (m : ℕ) (B : Y → Input α C₀ l)
    (h₁ : ∀ t, lo ≤ a t) (h₂ : ∀ t, a t ≤ exp ((2*H+1)*l)) :
    (∑' j, reserve C H lo A m B a j) ≤ cost lo A l m * upperPower α C l := by
  unfold reserve
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (p.2.2.2.2.2.2 B a h₁ h₂).2.1
    (cost_pos p.2.2.1 A l m).le

include ha ha'
omit [CompactSpace Y] in
theorem input (m : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hB : Continuous B) (hc : Continuous a) (hd : Continuous b)
    (hb : ∀ t, b t ∈ Icc (0:ℝ) (q l ^ A))
    (W : Weights Y) (hw : ∀ t, W.w t = 1)
    (hω : ∀ t, W.ω t ≤ 1) (hρ : ∀ t, W.ρ t ≤ a t) (K : ℝ≥0∞) :
    YoungStrip.Late.Input (grid H l) K W ε m (signal C H B a b)
      (reserve C H lo A m B a) := by
  obtain ⟨hα,h₀,hlo,hR,hΞ,hcut,hs⟩ := p
  obtain ⟨hs,_,hpeak⟩ := hs B a ha ha'
  obtain ⟨t⟩ := ‹Nonempty Y›
  refine ⟨⟨fun j => mul_nonneg (cost_pos hlo A l m).le
    ((norm_nonneg _).trans (hpeak t j 0 (by simp))),hs.mul_left _,?_⟩,hε,hε',hw,
    fun t j => (entire t j).differentiableOn,
    signal_temporal hα h₀ hR hB hc hd C H⟩
  intro s j
  exact priced_mode hlo hΞ hcut W K B s (ha s) (hb s) (hω s) (hρ s) H m j (hpeak s j)

end Platform
end GsqgSingular.PreparedOld.Late
