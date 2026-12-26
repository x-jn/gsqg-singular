/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzShift
public import GsqgSingular.LateGraphPrices
public import GsqgSingular.PacketBudgetGraph
public import GsqgSingular.PreparedYoungPrice

@[expose] public section

/-!
# Price of the two actual background profiles

At the joining time the slow correction is still measured by ε².
The contribution of higher harmonics contains the square of the
instantaneous amplitude. These two bounds interact differently with
the energy denominator.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator

open Filter StripTimes PacketBudget
open PreparedYoung.Packet (highSize high_early high_late)

variable {I : LateGraph.Range} {P : Moving} {α d E l C : ℝ} {m b c : ℕ}

theorem eps_one (l : ℝ) (h : 1 ≤ nextScale l) : epsilon l ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr
    (rpow_pos_of_pos (zero_lt_one.trans_le h) (1/15:ℝ)).le)

theorem decay {x : LateGraph.Range.Price E} (hx : I.Bounded x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      x l A * epsilon l ≤ δ := by
  obtain ⟨n,hn⟩ := hx
  filter_upwards [hn,eps_small hδ (n:ℝ)] with l hl he A hA
  rw [Real.rpow_natCast] at he
  exact (mul_le_mul_of_nonneg_right (hl A hA).2 (epsilon_pos l).le).trans he

theorem decay_square {x : LateGraph.Range.Price E} (hx : I.Bounded x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      x l A * epsilon l ^ 2 ≤ δ := by
  filter_upwards [decay hx hδ] with l hl A hA
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hl A hA) (epsilon_pos _).le).trans
    (mul_le_of_le_one_right hδ.le (eps_one l A.large))

theorem decay_start {x : LateGraph.Range.Price E} (hx : I.Bounded x) (α : ℝ) (b c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      x l A * epsilon l ^ 2 ≤ (A.clock α b c).r₀ := by
  filter_upwards [decay_square (hx.mul (I.bound_L.pow 78)) zero_lt_one] with l hl A hA
  exact (le_div_iff₀ (pow_pos A.positive _)).mpr
    ((mul_right_comm _ _ _).trans_le (hl A hA))

theorem fade (hd : 0 < d) {x : LateGraph.Range.Price E} (hx : I.Bounded x)
    (α : ℝ) (b c : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi → d ≤ A.c₀ →
      x l A * (A.clock α b c).re ≤ epsilon l ^ 2 ∧
      x l A * (A.clock α b c).re ≤ (A.clock α b c).r₀ := by
  obtain ⟨n,hn⟩ := hx
  filter_upwards [hn,linear_decay hd n] with l hl h A hA hd'
  let P := A.clock α b c
  have he : 0 < epsilon l := epsilon_pos _
  have he₁ := eps_one l A.large
  have hr : P.r₀ ≤ 1 := (div_le_one (pow_pos A.positive 78)).mpr (one_le_pow₀ A.large)
  have hh : P.re ≤ P.r₀ * exp (-d * nextScale l) := by
    change P.r₀ * exp (P.h * -P.S) ≤ _
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) P.rpos.le
    rw [mul_neg,neg_mul]
    exact neg_le_neg ((mul_le_mul_of_nonneg_right hd' A.positive.le).trans_eq
      (A.growth_duration α b c).symm)
  have h₀ : x l A * P.re ≤ P.r₀ * epsilon l ^ 3 := by
    rw [Real.rpow_natCast] at h
    refine (mul_le_mul (hl A hA).2 hh P.re_pos.le (pow_nonneg (q_pos _).le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h P.rpos.le
  exact ⟨h₀.trans ((mul_le_of_le_one_left (by positivity) hr).trans
    (pow_le_pow_of_le_one he.le he₁ (by decide : (2:ℕ) ≤ 3))),
    h₀.trans (mul_le_of_le_one_right P.rpos.le (pow_le_one₀ he.le he₁))⟩

theorem terminal_cap (P : Moving) (t : P.Time) : P.r t ≤ P.r₀ :=
  Propagator.amplitude_le P.rpos.le P.growth t.property.2

theorem allowance_cap (P : Moving) (t : P.Time) : P.allowance t ≤ P.r₀ :=
  Propagator.amplitude_le P.rpos.le P.growth (max_le t.property.2 (neg_nonpos.mpr P.Spos.le))

theorem energy_cap (he : P.Γ * P.re ≤ P.r₀) (t : P.Time) (ht : (t:ℝ) ∈ P.J) :
    P.v t ≤ 2 * P.r₀ ∧ P.v t ≤ (P.Γ + 1) * P.r t := by
  rw [Moving.v,energyWeight,ite_eq_right (not_lt.mpr ht.1),two_mul,add_mul,one_mul]
  exact ⟨add_le_add he (terminal_cap P t),
    add_le_add (mul_le_mul_of_nonneg_left (P.r_mono ht.1) P.Γpos.le) le_rfl⟩

theorem power_cap (hL : 4 ≤ P.L) (hr : P.r₀ = 1/P.L^78) : 4 * P.L^7 * P.r₀ ≤ 1 := by
  rw [hr,mul_one_div,div_le_one (pow_pos P.Lpos _)]
  exact (mul_le_mul_of_nonneg_right hL (pow_nonneg P.Lpos.le _)).trans
    ((pow_succ' P.L 7).symm.trans_le (pow_le_pow_right₀ P.large (by decide)))

theorem highSize_nonneg (P : Moving) (l : ℝ) (t : P.Time) : 0 ≤ highSize P l t := by
  refine add_nonneg (sq_nonneg _) ?_
  split
  · exact le_rfl
  · exact (PreparedYoung.Packet.square_pos ..).le

theorem high_le (hL : 4 * P.L^7 * P.r₀ ≤ 1) (l : ℝ) (t : P.Time) :
    highSize P l t ≤ epsilon l ^ 2 + P.r t / 2 := by
  have h := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.large (by decide : 2 ≤ 7))
    (P.r_pos t).le).trans (mul_le_mul_of_nonneg_left (terminal_cap P t)
      (pow_nonneg P.Lpos.le _))
  have hh : P.L^2 * P.r t ≤ 1/2 := by linarith only [h,hL]
  exact (high_late l).trans (add_le_add le_rfl
    ((show P.L^2 * P.r t^2 = P.L^2 * P.r t * P.r t by ring).trans_le
      ((mul_le_mul_of_nonneg_right hh (P.r_pos t).le).trans_eq (by ring))))

theorem high_charge (hL : 4 * P.L^7 * P.r₀ ≤ 1)
    (he : P.Γ * P.re ≤ P.r₀) (hp : 2 * epsilon l ^ 2 ≤ P.r₀)
    (hi : P.L * P.D * P.jetCost m * epsilon l ^ 2 ≤ 1)
    (hj : 2 * P.L^5 * (P.Γ+1) * epsilon l ^ 2 ≤ P.r₀) (t : P.Time) (k : ℝ) :
    Charge P m t k (highSize P l t) 1 := by
  have hl := P.Lpos
  have hr := P.rpos
  have ht := P.r_pos t
  refine ⟨highSize_nonneg P l t,zero_le_one,?_,fun h => ?_,fun h => ?_⟩
  · linarith only [hp,terminal_cap P t,high_le hL l t]
  · rw [high_early h,mul_one]
    exact hi.trans P.energy
  · obtain ⟨h₁,h₂⟩ := energy_cap he t h
    have h₃ := mul_le_mul_of_nonneg_right (fee_range P.large k).2 (P.v_pos t).le
    refine (mul_le_mul h₃ (high_late l) (highSize_nonneg P _ _)
      (mul_nonneg (pow_nonneg hl.le _) (P.v_pos _).le)).trans ?_
    rw [mul_add,mul_one]
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
      (pow_nonneg hl.le 5)) (sq_nonneg (epsilon l))
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (pow_nonneg hl.le 5)) (mul_nonneg (pow_nonneg hl.le 2) (sq_nonneg (P.r t)))
    have h₄ := mul_le_mul_of_nonneg_left (terminal_cap P t)
      (show 0 ≤ 4 * P.L^7 by positivity)
    linarith only [hu,hv,mul_le_mul_of_nonneg_right hj ht.le,
      mul_le_mul_of_nonneg_right (h₄.trans hL) (mul_nonneg hr.le ht.le)]

theorem principal_charge {A : ℝ} (ha : 1 ≤ A)
    (he : P.Γ * P.re ≤ P.r₀) (hp : 2 * epsilon l ^ 2 ≤ P.r₀)
    (hi : P.L * P.D * P.jetCost m * epsilon l ^ 2 ≤ 1)
    (h : P.Time → ℝ) (hn : ∀ t, 0 ≤ h t)
    (h₁ : ∀ t : P.Time, (t:ℝ) ∈ P.I → h t ≤ epsilon l ^ 2)
    (h₂ : ∀ t : P.Time, (t:ℝ) ∈ P.J → h t ≤ A / 2 * P.r t) (t : P.Time) :
    Charge P m t 1 (h t) A ∧ h t ≤ A * (epsilon l ^ 2 + P.allowance t) := by
  have ha₀ := zero_le_one.trans ha
  have ht : h t ≤ P.r₀ * A ∧ h t ≤ A * (epsilon l ^ 2 + P.allowance t) := by
    rcases P.cover t with hu|hu
    · exact ⟨(h₁ t hu).trans ((by linarith only [hp,P.rpos] : epsilon l^2 ≤ P.r₀).trans
        (le_mul_of_one_le_right P.rpos.le ha)), (h₁ t hu).trans
          ((le_mul_of_one_le_left (sq_nonneg _) ha).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (P.allowance_pos t).le) ha₀))⟩
    have h' := (h₂ t hu).trans (mul_le_mul_of_nonneg_right
      (half_le_self ha₀) (P.r_pos t).le)
    exact ⟨h'.trans ((mul_le_mul_of_nonneg_left (terminal_cap P t) ha₀).trans_eq
      (mul_comm ..)), h'.trans (mul_le_mul_of_nonneg_left
        ((P.r_mono (le_max_left _ _)).trans (le_add_of_nonneg_left (sq_nonneg _))) ha₀)⟩
  refine ⟨⟨hn t,ha₀,ht.1,fun hu => ?_,fun hu => ?_⟩,ht.2⟩
  · exact (mul_le_mul_of_nonneg_left (h₁ t hu) (mul_nonneg
      (mul_nonneg P.Lpos.le P.Dpos.le) (P.jetCost_pos m).le)).trans
        (hi.trans (one_le_mul_of_one_le_of_one_le P.energy ha))
  · rw [show fee P.L 1 = 1 by norm_num [fee],one_mul]
    exact (mul_le_mul (energy_cap he t hu).1 (h₂ t hu) (hn t)
      (mul_nonneg (by norm_num) P.rpos.le)).trans_eq (by ring)

theorem bounds (I : LateGraph.Range) (hd : 0 < d) (α E : ℝ) (b c m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi → d ≤ A.c₀ →
      let P := A.clock α b c
      4 * P.L^7 * P.r₀ ≤ 1 ∧ P.Γ * P.re ≤ P.r₀ ∧
      2 * epsilon l ^ 2 ≤ P.r₀ ∧ P.L * P.D * P.jetCost m * epsilon l ^ 2 ≤ 1 ∧
      2 * P.L^5 * (P.Γ+1) * epsilon l ^ 2 ≤ P.r₀ := by
  have h₂ := I.bound_const (E := E) (by norm_num : (0:ℝ) ≤ 2)
  have hg := I.bound_q (E := E) |>.pow b
  have hi := (I.bound_L.mul (I.bound_q.pow (WeightedStep.earlyExp E b))).mul
    (I.bound_jet (E := E) α b c m)
  have hj := (h₂.mul (I.bound_L.pow 5)).mul (hg.add (I.bound_const zero_le_one))
  filter_upwards [tendsto_next.eventually_ge_atTop 4,fade hd hg α b c,decay_start h₂ α b c,
    decay_square hi zero_lt_one,decay_start hj α b c] with l hl he hp hi' hj' A hA hd'
  exact ⟨power_cap (P := A.clock α b c) hl rfl,(he A hA hd').2,hp A hA,hi' A hA,hj' A hA⟩

end GsqgSingular.LateLipschitz
