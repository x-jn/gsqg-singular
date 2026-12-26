/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateComposition
public import GsqgSingular.YoungStripLatePrices

@[expose] public section

/-!
# Absorption after the change of clock

The gradient estimate pays the inverse velocity and both conversions
between graph norms. No lower bound on the joining amplitude enters.
The constants may depend on α and the positive terminal frequency.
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
open LateGraph (Moving)
open YoungStrip.Late (plain)
open Propagator (jetRatio)
open StripTimes (q_ge_one width width_pos)
open scoped GsqgSingular.LateGraph.Moving

def charge (α C lo A l : ℝ) (m : ℕ) :=
  YoungStrip.Late.constant m * (cost lo A l m * upperPower α C l)

theorem charge_pos (α C : ℝ) (hlo : 0 < lo) (A l : ℝ) (m : ℕ) :
    0 < charge α C lo A l m := by
  have h := width_pos α l
  have hq := q_pos l
  refine mul_pos (YoungStrip.Late.constant_pos _) (mul_pos (cost_pos hlo A l m) ?_)
  unfold upperPower
  positivity

theorem charge_small (ha : 1 < α) (C lo A b : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, q l ^ b * charge α C lo A l m ≤ epsilon l ^ 3 := by
  let c := YoungStrip.Late.constant m * fee lo m * 2
  filter_upwards [StripTimes.tendsto_q.eventually_ge_atTop c,
    PacketBudget.gradient_small ha (1+b+A+(2002+4*C))] with l hc hh
  have hp := q_pos l
  have hw := width_pos α l
  have hx : 0 < upperPower α C l := by unfold upperPower; positivity
  calc
    _ = c * (q l ^ b * q l ^ A * upperPower α C l) := by unfold charge cost c; ring
    _ ≤ q l * (q l ^ b * q l ^ A * upperPower α C l) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = q l ^ (1+b+A+(2002+4*C)) * width α l ^ (-2*(α-1)/5) := by
      unfold upperPower
      rw [Real.rpow_add hp (1+b+A) (2002+4*C),Real.rpow_add hp (1+b) A,
        Real.rpow_add hp 1 b,Real.rpow_one]
      ring
    _ ≤ _ := hh

theorem clock_fits (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A ≤ exp ((2*H+1)*l) := by
  filter_upwards [PacketBudget.radius_large (zero_lt_one.trans ha) hu
    (by norm_num : (1:ℝ) ≤ 20) zero_lt_one A,
    PacketBudget.box_growth zero_lt_one α,eventually_ge_atTop 0] with l hr hg hl
  rw [one_mul] at hr hg
  refine ((hr.trans (PacketBudget.box_large ha l)).trans hg).trans (exp_monotone ?_)
  nlinarith only [mul_nonneg hH hl]

def Affordable (P : Moving) (α C lo A l : ℝ) (m : ℕ) : Prop :=
  let D := charge α C lo A l m
  D ≤ epsilon l ^ 2 ∧ P.yCost m * D ≤ epsilon l ^ 2 ∧
    P.yCost m * D * P.jetCost m ≤ epsilon l ^ 2

theorem affordable (ha : 1 < α) (hlo : 0 < lo) (C A : ℝ) (N m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.yCost m ≤ q l ^ N → P.jetCost m ≤ q l ^ N →
      Affordable P α C lo A l m := by
  filter_upwards [charge_small ha C lo A (N+N : ℝ) m,
    PacketBudget.tendsto_next.eventually_gt_atTop 0] with l hh hl P hy hj
  rw [Real.rpow_add (q_pos l),Real.rpow_natCast] at hh
  have hp := (charge_pos α C hlo A l m).le
  have hu : 1 ≤ q l ^ N := one_le_pow₀ (q_ge_one _)
  have hq := zero_le_one.trans hu
  have he : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_pos_of_pos hl _).le)
  have hs := hh.trans (pow_le_pow_of_le_one (exp_pos _).le he (by decide : 2 ≤ 3))
  have hs' := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq hu) hp).trans hs
  refine ⟨(le_mul_of_one_le_left hp hu).trans hs', (mul_le_mul_of_nonneg_right hy hp).trans hs',?_⟩
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hy hj (P.jetCost_pos _).le hq) hp).trans hs

theorem affordable_exact (ha : 1 < α) (hlo : 0 < lo) (C A r : ℝ) (N m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving,
      P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S ≤ r * nextScale l →
      P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ N → P.D ≤ q l ^ N →
        Affordable P α C lo A l m := by
  filter_upwards [affordable ha hlo C A (YoungStrip.Late.power α N m) m,
    YoungStrip.Late.prices α r N m] with l h hp P h₀ hs hη hB hD
  obtain ⟨_,hy,hj⟩ := hp P h₀ hs hη hB hD
  exact h P hy hj

namespace Platform
variable {P : Moving} {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ}
    (p : Platform α C C₀ H lo l) (h₁ : ∀ t, lo ≤ L t)
    (h₂ : ∀ t, L t ≤ exp ((2*H+1)*l))

include p h₁ h₂
theorem form (m : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hR : Continuous R) (hL : Continuous L) (hU : Continuous U)
    (hb : ∀ t, U t ∈ Icc 0 (q l ^ A)) (hf : ∀ t, P.base ≤ L t) :
    Form P ε C H l m R L U (reserve C H lo A m R L) :=
  p.input h₁ h₂ m hε hε' hR hL hU hb (YoungStrip.Late.uniform P.W)
    (fun _ => rfl) (fun _ => le_rfl) (fun t => (P.radius_bounds t).2.trans (hf t)) _

theorem controlled (h : Form P ε C H l m R L U (reserve C H lo A m R L))
    (hw : Affordable P α C lo A l m) :
    Control P ε C H l m h.send := by
  have hd := charge_pos α C p.2.2.1 A l m
  have hc := p.reserve_sum A m R h₁ h₂
  refine ⟨fun _ hu => h.parity hu p.2.2.2.2.1 (fun t => p.2.2.1.trans_le (h₁ t)),
    charge α C lo A l m,hd.le,hw.1,hw.2.1,hw.2.2,?_⟩
  intro u v hu hv
  exact (h.norm_le hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (YoungStrip.Late.constant_pos m).le) (norm_nonneg _))

end Platform
end GsqgSingular.PreparedOld.Late
