/- Jianuo Xu, 2026. CC BY 4.0. The chart argument in GraphLevelPeriodic
   adapts x-jn/gsqg-blowup, Gsqg/StripMap.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.YoungStripLatePeriodic

@[expose] public section

/-!
# Smoothness of the horizontal periodization, including the seam
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped (Grid)
open GraphLevel (abs_center center_gap center_translates)
open Synthesis (rotatedGradient)
open Filter
open scoped ContDiff Topology

namespace Late

section
variable {G : Grid} {k R : ℝ} {φ : Field} {z : Point}
    (hk : 0 < k) (hw : R < G.period/k/2)
    (hf : ∀ p : Point, R ≤ |p.1| → φ p = 0)

include hk hw hf

/-- The periodic extension agrees with the physical field on an open
neighborhood of the entire closed cell. -/
theorem repeated_chart (hz : |z.1| < G.period/k - R) :
    repeated G k φ z = φ z := by
  rcases z with ⟨x,y⟩
  change |x| < G.period/k - R at hz
  rw [repeated_center G hk]
  have hp := div_pos G.period_pos hk
  by_cases he : GraphLevel.center hp x = x
  · rw [he]
  have hs := (center_gap hp he).trans (abs_sub _ _)
  have ht := abs_center hp x
  rw [hf (GraphLevel.center hp x,y) (by change R ≤ |GraphLevel.center hp x|; linarith only [hs,hz]),
    hf (x,y) (by change R ≤ |x|; linarith only [hs,ht,hw])]

theorem repeated_shift (n : ℤ) (hz : |z.1 - n • (G.period/k)| < G.period/k - R) :
    repeated G k φ z = φ (z - (n • (G.period/k),0)) := by
  rw [← repeated_chart hk hw hf (z:=z - (n • (G.period/k),0)) hz]
  simp only [Prod.sub_def,sub_zero]
  exact ((repeated_periodic G hk φ z.2).sub_zsmul_eq (x:=z.1) n).symm

theorem repeated_local (n : ℤ)
    (h : |z.1 - n • (G.period/k)| < G.period/k - R) :
    repeated G k φ =ᶠ[𝓝 z] fun p => φ (p - (n • (G.period/k),0)) := by
  have hc : Continuous (fun p : Point => |p.1 - n • (G.period/k)|) :=
    (continuous_fst.sub continuous_const).abs
  exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hp =>
    repeated_shift hk hw hf n hp

theorem repeated_smooth {d : ℕ∞ω} (hs : ContDiff ℝ d φ) :
    ContDiff ℝ d (repeated G k φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hp := div_pos G.period_pos hk
  obtain ⟨n,hn⟩ := center_translates hp p.1
  have h : |p.1 - n • (G.period/k)| < G.period/k - R := by
    rw [hn]
    linarith only [hw,abs_center hp p.1]
  exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (repeated_local (z:=p) hk hw hf n h)

theorem repeated_derivative (z : Point) :
    fderiv ℝ (repeated G k φ) z =
      fderiv ℝ φ (GraphLevel.center (div_pos G.period_pos hk) z.1,z.2) := by
  have hp := div_pos G.period_pos hk
  obtain ⟨n,hn⟩ := center_translates hp z.1
  have h : |z.1 - n • (G.period/k)| < G.period/k - R := by
    rw [hn]
    linarith only [hw,abs_center hp z.1]
  rw [(repeated_local (z:=z) hk hw hf n h).fderiv_eq,fderiv_comp_sub]
  simp only [Prod.sub_def,sub_zero,hn]

theorem repeated_velocity (z : Point) :
    rotatedGradient (repeated G k φ) z =
      rotatedGradient φ (GraphLevel.center (div_pos G.period_pos hk) z.1,z.2) := by
  rw [rotatedGradient,rotatedGradient,repeated_derivative hk hw hf]

theorem repeated_equal (h : |z.1| < G.period/k - R) :
    repeated G k φ =ᶠ[𝓝 z] φ := by
  have hc : Continuous (fun p : Point => |p.1|) := continuous_fst.abs
  exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hp =>
    repeated_chart hk hw hf hp

theorem repeated_derivative_cell (h : |z.1| ≤ G.period/k/2) :
    fderiv ℝ (repeated G k φ) z = fderiv ℝ φ z :=
  (repeated_equal (z:=z) hk hw hf (by linarith only [h,hw] : |z.1| < G.period/k-R)).fderiv_eq

theorem repeated_velocity_cell (h : |z.1| ≤ G.period/k/2) :
    rotatedGradient (repeated G k φ) z = rotatedGradient φ z := by
  rw [rotatedGradient,rotatedGradient,repeated_derivative_cell (z:=z) hk hw hf h]

theorem repeated_even (he : Function.Even φ) : Function.Even (repeated G k φ) := by
  rintro ⟨x,y⟩
  have hp := div_pos G.period_pos hk
  obtain ⟨n,hn⟩ := center_translates hp x
  have ht : |(-(x,y) : Point).1 - (-n) • (G.period/k)| < G.period/k - R := by
    have ha : (-(x,y) : Point).1 - (-n) • (G.period/k) = -(x - n • (G.period/k)) := by
      simp only [Prod.fst_neg,neg_smul]
      abel
    rw [ha,abs_neg,hn]
    linarith only [hw,abs_center hp x]
  rw [repeated_shift hk hw hf (-n) ht,repeated_center G hk]
  have heq : -(x,y) - ((-n) • (G.period/k),0) = -(GraphLevel.center hp x,y) := by
    rw [← hn,neg_smul]
    ext <;> simp
    abel
  rw [heq,he]

end

open PacketBudget (radius boxSize)
open StripTimes (q q_ge_one width width_pos)
open PreparedYoung (packetGrid potential velocity Accurate)

variable {α H : ℝ}

theorem support_box (ha : 1 < α) (l : ℝ) : radius α 25 l ≤ boxSize α l := by
  have hD : 1 ≤ width α l := Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  exact (Real.rpow_le_self_of_one_le hD (show 1-(α-1)/25 ≤ 1 by linarith)).trans
    (le_mul_of_one_le_right (width_pos α l).le
      (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ) ≤ 1000)))

/-- The support allowance is less than a quarter period, uniformly
over the range of instantaneous frequencies. -/
theorem seam_room (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ k : ℝ, 0 < k → k ≤ q l ^ A →
    4 * radius α 25 l < (packetGrid H l).period / k := by
  filter_upwards [PreparedYoung.packet_period hH α,
    PacketBudget.radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 25)
      zero_lt_one A,
    PacketBudget.box_growth zero_lt_one α,eventually_ge_atTop 0] with l hp hL hg hl
  intro k hk hm
  rw [one_mul] at hL hg
  have hr := support_box ha l
  have hb : k ≤ Real.exp ((2*H+1)*l) := by
    refine (((hm.trans hL).trans hr).trans hg).trans (Real.exp_monotone ?_)
    nlinarith only [mul_nonneg hH hl]
  have he := hp k hk hb
  rw [PreparedYoung.mesh,div_div_eq_mul_div] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by norm_num)) he

/-- Smoothness and recovery of the prepared velocity at every point
of the closed physical cell, including the boundary. -/
theorem repeated_accurate {d R k : ℝ} {G : Grid} {f : Field}
    (hk : 0 < k) (hw : R < G.period/k/2) (h : Accurate α d R f) :
    let ψ := repeated G k (potential α d f)
    ContDiff ℝ ∞ ψ ∧ Function.Even ψ ∧
    (∀ y, Function.Periodic (fun x => ψ (x,y)) (G.period/k)) ∧
    (∀ p : Point, |p.1| ≤ G.period/k/2 →
      ψ =ᶠ[𝓝 p] potential α d f ∧ rotatedGradient ψ p = velocity α d f p ∧
      (1/2 ≤ |p.2| → rotatedGradient ψ p = EarlyKernel.Kd α d f p)) ∧
    (∀ p : Point, rotatedGradient ψ p =
      velocity α d f (GraphLevel.center (div_pos G.period_pos hk) p.1,p.2)) := by
  intro ψ
  have hs : ∀ p : Point, R ≤ |p.1| → potential α d f p = 0 :=
    fun p hp => (h.2.2.2.2.1 p hp).1
  refine ⟨repeated_smooth hk hw hs h.1,repeated_even hk hw hs h.2.2.1,
    repeated_periodic G hk _,?_,repeated_velocity hk hw hs⟩
  intro p hp
  have hd : rotatedGradient ψ p = velocity α d f p :=
    repeated_velocity_cell hk hw hs hp
  exact ⟨repeated_equal hk hw hs (by linarith only [hp,hw]),hd,
    fun hy => hd.trans (h.2.2.2.1 p hy).2.2.2⟩

open Scales FrameChain
open TrialUpdate (Trials packetRate)

/-- The threshold precedes every strip, truncation, moving data set
and admissible physical horizontal frequency. -/
theorem repeated_trial {lo c C : ℝ} (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hC : 1 ≤ C) (hl : 0 < lo) (Cₘ A : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    ∀ s : ℝ, (∀ z, (y z).admissible c C s i) →
      let l := Scales.L b i
      let G := packetGrid C l
      ∀ z, ∀ t ∈ Icc 0 (T b), ∀ k ∈ Icc lo (q l ^ A),
        let f := TrialYoung.movingData ha hu.le B n i z (y z) t
        let d := radius α 20 l
        let ψ := repeated G k (potential α d f)
        4 * radius α 25 l < G.period / k ∧
        ContDiff ℝ ∞ ψ ∧ Function.Even ψ ∧
        (∀ r, Function.Periodic (fun x => ψ (x,r)) (G.period/k)) ∧
        ∀ p : Point, |p.1| ≤ G.period/k/2 →
          ψ =ᶠ[𝓝 p] potential α d f ∧ rotatedGradient ψ p = velocity α d f p ∧
          (1/2 ≤ |p.2| → rotatedGradient ψ p = EarlyKernel.Kd α d f p) := by
  filter_upwards [PreparedYoung.trial_source ha hu hc hC hl Cₘ A m,
    eventually_all_L (seam_room ha hu (zero_le_one.trans hC) A)] with b hs hp
  intro δ hδ Ω B n i y hy s had l G z t ht k hk f d ψ
  obtain ⟨hw,hf⟩ := hs δ hδ Ω B n i y hy s had
  have h₀ : 0 < k := hl.trans_le hk.1
  have he : 4 * radius α 25 l < G.period/k := hp i k h₀ hk.2
  have h₁ : radius α 25 l < G.period/k/2 :=
    by linarith only [he,PacketBudget.radius_pos α 25 l]
  obtain ⟨h₂,h₃,h₄,h₅,_⟩ := repeated_accurate h₀ h₁ (hf.accurate ha hu hw z ht)
  exact ⟨he,h₂,h₃,h₄,h₅⟩

end Late
end GsqgSingular.YoungStrip

