/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSource
public import GsqgSingular.LateProfileScales
public import GsqgSingular.PacketBudgetSource
public import GsqgSingular.PacketBudgetCarrier
public import GsqgSingular.PropagatorJetScale

@[expose] public section

/-!
# Evaluated correction on both time windows

The factor from the large horizontal scale is applied to the
exponentially small precursor only. On the active interval the
vertical jet price is paid from the prescribed iteration radius.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Filter Real
namespace GsqgSingular.LateProfile.Lattice
open StripTimes PacketBudget Propagator LateGraph

variable {α d R β L l : ℝ} {b c m : ℕ} {P : Moving}

private theorem eta_power (L α : ℝ) (m : ℕ) :
    ((jetRatio α L)⁻¹)^(m+1) = L^loss α m := by
  rw [jetRatio,one_div,inv_pow (L^40) (singularOrder α),inv_inv,
    ← pow_mul L 40 (singularOrder α),← pow_mul,← Real.rpow_natCast]
  simp only [loss,FirstScale.lossOrder,singularOrder,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]

theorem small_component (hL : 1 ≤ L) (hβ : ballPower α m ≤ β) :
    ((jetRatio α L)⁻¹)^(m+1) * L^(-β) ≤ L^(-77:ℝ) := by
  rw [eta_power,← Real.rpow_add (zero_lt_one.trans_le hL)]
  apply Real.rpow_le_rpow_of_exponent_le hL
  unfold ballPower at hβ
  linarith only [hβ,loss_nonneg α m]

theorem graph_discount (hβ : ballPower α m ≤ β)
    (hη : P.η = jetRatio α P.L) (t : P.Time) :
    P.w m t * P.L^(-β) ≤ P.B^(m+1) * P.re + P.L^(-77:ℝ)*P.r t := by
  have hb : 0 ≤ β := by linarith only [ballPower_ge α m,hβ]
  rw [Moving.w,jetWeight,add_mul]
  refine add_le_add (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg P.Bpos.le _) P.re_pos.le)
    (Real.rpow_le_one_of_one_le_of_nonpos P.large (neg_nonpos.mpr hb))) ?_
  rw [mul_right_comm,hη]
  exact mul_le_mul (small_component P.large hβ)
    (show activeAmplitude P.r₀ P.h P.S t ≤ P.r t from by
      unfold activeAmplitude
      split
      · exact (P.r_pos _).le
      · exact le_rfl)
    (activeAmplitude_nonneg P.rpos.le _ _ _) (Real.rpow_pos_of_pos P.Lpos _).le

theorem precursor_gain (hd : 0 < d) (b c m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.B = q l ^ c → P.r₀ ≤ 1 →
    d*nextScale l ≤ P.h*P.S → ∀ H : ℝ, 0 ≤ H → H ≤ q l ^ b →
      2 * (2^m * H^m) * (P.B^(m+1)*P.re) ≤ epsilon l^3 := by
  filter_upwards [tendsto_q.eventually_ge_atTop ((2:ℝ)*2^m),
    linear_decay hd ((1 + b*m + c*(m+1) : ℕ):ℝ)] with l hq h
  intro P hB hr hS H hH hH'
  have hv : P.re ≤ exp (-d*nextScale l) := by
    change P.r₀ * exp (P.h * -P.S) ≤ _
    refine (mul_le_of_le_one_left (exp_pos _).le hr).trans (exp_le_exp.mpr ?_)
    rw [mul_neg,neg_mul]
    exact neg_le_neg hS
  rw [Real.rpow_natCast,pow_add,pow_add,pow_one,pow_mul,pow_mul] at h
  rw [← mul_assoc,← mul_assoc,hB]
  have hp := q_pos l
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul hq (pow_le_pow_left₀ hH hH' m) (by positivity) hp.le)
      (by positivity)) hv P.re_pos.le (by positivity)) h

theorem correction_cost (hd : 0 < d)
    (hβ : ballPower α m ≤ β) (b c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.B = q l ^ c →
      P.η = jetRatio α P.L → P.r₀ ≤ 1 → d*nextScale l ≤ P.h*P.S →
      ∀ s : P.Time, ∀ H : ℝ, 0 ≤ H → H ≤ q l ^ b →
      (-P.S ≤ s.val → H ≤ R) →
      let B := 2^m * P.w m s * (nextScale l)^(-β) * H^m
      (s.val ≤ -P.S → B ≤ epsilon l^3) ∧
      (-P.S ≤ s.val → B ≤ epsilon l^3 + (nextScale l)^(-76:ℝ)*P.r s) := by
  filter_upwards [precursor_gain hd b c m,
    tendsto_next.eventually_ge_atTop (2^m*R^m)] with l hp hL
  intro P hL' hB hη hr hS s H hH hH' hw B
  let D := 2^m * H^m
  have hD : 0 ≤ D := by unfold D; positivity
  let A := P.B^(m+1)*P.re
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg P.Bpos.le _) P.re_pos.le
  have hfirst : 2*D*A ≤ epsilon l^3 := hp P hB hr hS H hH hH'
  have h₀ : B ≤ D * (A + P.L^(-77:ℝ)*P.r s) := by
    have hs := graph_discount hβ hη s
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs hD)
    unfold B D
    rw [hL']
    ring
  constructor
  · intro he
    have hx : P.L^(-77:ℝ)*P.r s ≤ A := by
      refine (mul_le_of_le_one_left (P.r_pos _).le
        (rpow_le_one_of_one_le_of_nonpos P.large (by norm_num))).trans ?_
      exact (P.r_mono he).trans
        (le_mul_of_one_le_left P.re_pos.le (one_le_pow₀ P.jet))
    exact h₀.trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hx) hD).trans ((le_of_eq (by ring : D*(A+A)=2*D*A)).trans hfirst))
  intro he
  rw [mul_add,← mul_assoc D (P.L^(-77:ℝ)) (P.r s)] at h₀
  refine h₀.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (P.r_pos _).le))
  · nlinarith only [hfirst,mul_nonneg hD hA]
  have hx : D ≤ nextScale l :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH (hw he) m) (by positivity)).trans hL
  rw [← hL'] at hx ⊢
  refine (mul_le_mul_of_nonneg_right hx (rpow_pos_of_pos P.Lpos (-77)).le).trans_eq ?_
  rw [mul_comm,← Real.rpow_add_one P.Lpos.ne']
  norm_num

open Horizontal Horizontal.Capped
open GraphLevel.Estimates

theorem correction_bound (hd : 0 < d) (hR : 1 ≤ R)
    (hβ : ballPower α m ≤ β) (b c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.B = q l ^ c →
      P.η = jetRatio α P.L → P.r₀ ≤ 1 → d*nextScale l ≤ P.h*P.S →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
        {G : Grid} {e K a : ℝ} {s : P.Time}
        {O : Observation (VerticalJet.domain e) m E}
        {X : P.Paths G K (VerticalJet.domain e) m} {f : Field},
      0 < e → e ≤ 1/10 →
      Realizes X s f → (P.Z O).mass X ≤ (nextScale l)^(-β) →
      |a| ≤ q l ^ b → (-P.S ≤ s.val → |a| ≤ R) →
      let g := fun z : Point => f (a*z.1,z.2)
      (s.val ≤ -P.S → Bounded (domain e) m (epsilon l^3) g) ∧
      (-P.S ≤ s.val → Bounded (domain e) m
        (epsilon l^3 + (nextScale l)^(-76:ℝ)*P.r s) g) := by
  filter_upwards [correction_cost (R := R) hd hβ b c] with l hc
  intro P hL hB hη hr hS E _ _ G e K a s O X f he he' hu hx ha ha' g
  have hp := P.w_pos m s
  have hl : 0 < nextScale l := hL ▸ P.Lpos
  have hh := stretch_bound he (le_max_left 1 |a|) (le_max_right 1 |a|)
    (by positivity : 0 ≤ 2^m * P.w m s * nextScale l^(-β)) (graph_active he he' hu hx)
  have hw := hc P hL hB hη hr hS s (max 1 |a|) (le_trans zero_le_one (le_max_left _ _))
    (max_le (one_le_pow₀ (q_ge_one _)) ha) (fun hs => max_le hR (ha' hs))
  exact ⟨fun h => hh.enlarge (hw.1 h),fun h => hh.enlarge (hw.2 h)⟩

end GsqgSingular.LateProfile.Lattice
