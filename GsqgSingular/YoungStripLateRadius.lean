/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLatePrices
public import GsqgSingular.YoungStripLateOrdinary
public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-!
# Exterior source on the moving correction ball
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter
open StripTimes (q q_pos nextScale epsilon)
open scoped GsqgSingular.LateGraph.Moving
open PacketBudget (loss ballPower)
open LateGraph (Moving Observation)
open Propagator (jetRatio)

namespace Late

/-- The exact loss in the time-dependent vertical norm. -/
theorem ratio_power (L α : ℝ) (m : ℕ) :
    ((jetRatio α L)⁻¹)^(m+1) = L ^ loss α m := by
  rw [jetRatio,one_div,inv_pow (L^40) (Propagator.singularOrder α),inv_inv,
    ← pow_mul L 40 (Propagator.singularOrder α),← pow_mul,← Real.rpow_natCast]
  simp only [loss,FirstScale.lossOrder,Propagator.singularOrder,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]

theorem radius_price {r : ℝ} (hr : 0 < r) (α : ℝ) (A m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving,
      P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S = r * nextScale l →
      P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ A →
      ordinaryPrice P m * nextScale l ^ (-ballPower α m) ≤ 1/64 := by
  filter_upwards [PacketBudget.linear_decay hr (A*(m+1) : ℕ),
    PacketBudget.tendsto_next.eventually_ge_atTop 2] with l hd hL
  intro P h₀ hs hη hB
  have hl := one_le_two.trans hL
  have hp := zero_lt_one.trans_le hl
  have he : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_pos_of_pos hp _).le)
  have hq := hd.trans (pow_le_one₀ (StripTimes.epsilon_pos l).le he)
  rw [Real.rpow_natCast,pow_mul] at hq
  have h₁ : P.B^(m+1) * P.re ≤ P.r₀ := by
    change P.B^(m+1) * (P.r₀ * Real.exp (P.h * -P.S)) ≤ _
    rw [mul_neg,hs,← neg_mul,mul_left_comm]
    exact mul_le_of_le_one_right P.rpos.le
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ P.Bpos.le hB (m+1))
        (Real.exp_pos _).le).trans hq)


  have h₂ : (P.η⁻¹)^(m+1) * nextScale l ^ (-ballPower α m) ≤ 1 := by
    rw [hη,ratio_power,← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hl (by
      unfold ballPower
      linarith only [PacketBudget.loss_nonneg α m])
  have h₃ : nextScale l ^ (-ballPower α m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith only [PacketBudget.ballPower_ge α m])
  have h₄ : P.r₀ ≤ 1/128 := by
    rw [h₀]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (128:ℝ) ≤ 2^78).trans
        (pow_le_pow_left₀ (by norm_num) hL 78))
  rw [ordinaryPrice,add_mul,mul_right_comm ((P.η⁻¹)^(m+1))]
  refine (add_le_add ((mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg P.Bpos.le _) P.re_pos.le) h₃).trans h₁)
    (mul_le_of_le_one_left P.rpos.le h₂)).trans ?_
  linarith only [h₄]

variable {α : ℝ} {m : ℕ}


/-- A bound on the correction ball with one and the same threshold
for every observation map. -/
def OnBall {X : Type*} (P : Moving) (ε α C H l B : ℝ) (m : ℕ)
    (g : X → Graph P.W ε C H l m → Graph P.W ε C H l m) : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (O : Observation (domain ε) m F),
    ∀ z x, ‖plain P.W ε C H l m x‖ ≤ 1/64 →
    ∀ u : Graph P.W ε C H l m, (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m) →
      P.Y O (g z (x+u)) ≤ epsilon l ^ B ∧
      ∀ v : Graph P.W ε C H l m, (P.Z O).mass v ≤ nextScale l ^ (-ballPower α m) →
        P.Y O (g z (x+u) - g z (x+v)) ≤ epsilon l ^ B * (P.Z O).mass (u-v)

/-- The moving source estimate is uniform over the entire correction ball.
It requires an ordinary bound on the carrier only. In particular, one does
not pay B times the final amplitude when testing the radius. -/
theorem source_on_ball {r : ℝ} (hr : 0 < r) (A : ℕ) (B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving,
      P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S = r * nextScale l →
      P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ A → P.D ≤ q l ^ A →
      ∀ {X : Type*} [TopologicalSpace X] {ε C H T : ℝ} {a : X → Path}
        {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
        {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m},
        MovingEstimates P ε α C H l (Real.exp (-(7*r*nextScale l))) m a τ L U g →
        OnBall P ε α C H l B m g := by
  filter_upwards [radius_price hr α A m,
    source_scaled (α:=α) (m:=m) hr A B] with l hp h
  intro P h₀ hs hη hB hD X _ ε C H T a τ L U g hg F _ _ O z x hx u hu
  have h₁ (w : Graph P.W ε C H l m)
      (hw : (P.Z O).mass w ≤ nextScale l ^ (-ballPower α m)) :
      ‖plain P.W ε C H l m (x+w)‖ ≤ 1/32 :=
    in_radius P O hw (by linarith only [hx,hp P h₀ hs hη hB])
  obtain ⟨h₂,h₃⟩ := h P h₀ hs.le hη hB hD O hg z _ (h₁ u hu)
  exact ⟨h₂,fun v hv => by simpa only [add_sub_add_left_eq_sub] using h₃ _ (h₁ v hv)⟩

end Late
end GsqgSingular.YoungStrip

