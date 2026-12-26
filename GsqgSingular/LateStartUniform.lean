/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartConstants
public import GsqgSingular.LateStartModes

@[expose] public section

/-!
# Uniform length threshold before the trial and the observation
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open StripTimes PacketBudget Filter Propagator
open Moving.Stretch (data)

variable {α ε E Q l U Ω C B B' W c₀ : ℝ} {m i b c : ℕ} {φ : ℝ → ℝ}

structure ScaleBounds (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (I : LateGraph.Range) (A : Motion (nextScale l) E) (b c i : ℕ)
    (Ω U B B' W C R : ℝ) : Prop where
  margins : Margins (A.clock α b c) R (nextScale l^2) (epsilon l)
    (omitted (ballPower α m) (nextScale l)) (share (ballPower α m) (nextScale l))
  clock : ClockCosts (A.clock α b c) (A.stretch α b c) (data w hm hp) R
    (A.full w hm hp b c).cost ‖A.shearPath‖
  fixed : ConstantCosts w hm hp I (nextScale l^2)
  terminal : Motion.distance (nextScale l) ≤ I.lo
  remote : PacketBudget.remote α l ≤ epsilon l
  cutoff : 8 ≤ radius α 20 l
  current : B ≤ R
  successor : B' ≤ R
  window : W ≤ R
  shell : C ≤ nextScale l^2
  square : (nextScale l^2)^2 ≤ R
  caps : MainCaps m W Ω U (q l) (nextScale l^2)
  weight : q l^(i+1) ≤ R
  error : q l^(-(1/4):ℝ) ≤ omitted (ballPower α m) (nextScale l)

theorem scale_bounds (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (I : LateGraph.Range) (b c i : ℕ) (Ω U B B' W C : ℝ) (hc : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi → c₀ ≤ A.c₀ →
      ∃ R : ℝ, ScaleBounds w hm hp I A b c i Ω U B B' W C R := by
  obtain ⟨n,h₀⟩ := clock_costs (E := E) w hm hp I b c
  let j := n+i+1
  have ht := time_margins (E := E) (ballPower_ge α m) hc α b c j
  have hd := radius_large (zero_lt_one.trans w.lower) w.upper
    (by norm_num : (1:ℝ) ≤ 20) (by norm_num : (0:ℝ) < 1/8) 0
  filter_upwards [ht,h₀,constant_costs w hm hp I,
    tendsto_next.eventually (Motion.distance_eventually I),remote_small w.lower w.upper 0,hd,
    tendsto_q.eventually_ge_atTop B,tendsto_q.eventually_ge_atTop B',
    tendsto_q.eventually_ge_atTop W, tendsto_next.eventually_ge_atTop C,
    tendsto_next.eventually (Hyperplane.scaleQ_large 4),main_caps m W Ω U,
    frequencies (ballPower α m)] with l ht h₀ hf hi hr hd hB hB' hW hC hq hm' hF A hA hc₀
  let R := q l ^ (j+1)
  have hR : q l ≤ R := le_self_pow₀ (q_ge_one l) (Nat.succ_ne_zero _)
  have h := ht A hc₀
  have h₁ : PacketBudget.remote α l ≤ epsilon l := by
    rw [Real.rpow_zero,one_mul] at hr
    exact hr.trans (pow_le_of_le_one h.early.2.1 h.small (by decide))
  have h₂ : 8 ≤ radius α 20 l := by
    rw [Real.rpow_zero] at hd
    linarith only [hd]
  have h₃ : (nextScale l^2)^2 ≤ R := by
    rw [← pow_mul]
    exact le_trans (show nextScale l ^ 4 ≤ q l from hq) hR
  exact ⟨R,h,h₀ A hA R (pow_le_pow_right₀ (q_ge_one l) (by unfold j; omega)),
    hf,hi,h₁,h₂,hB.trans hR,hB'.trans hR,hW.trans hR,
    hC.trans (le_self_pow₀ A.large (by decide)),h₃,hm',
    pow_le_pow_right₀ (q_ge_one l) (by unfold j; omega),hF⟩

end GsqgSingular.LateStart
