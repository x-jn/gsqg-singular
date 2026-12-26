/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzScalar
public import GsqgSingular.LateLipschitzRemainder
public import GsqgSingular.LateLipschitzShearDiff
public import GsqgSingular.LateIterationSafety

@[expose] public section

/-!
# Uniform bounds for the motion

The terminal bound on the actual shear follows from its approximation
and the clock law. The same square of the jet allowance controls both
the shear and the nonlinear remainder. All thresholds are independent
of the exterior path.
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

variable {I : LateGraph.Range} {P : Moving} {α d E l C L R : ℝ} {m b c : ℕ}

def terminal (I : LateGraph.Range) := I.hi + 1
def inverse (I : LateGraph.Range) := max 1 I.lo⁻¹

theorem terminal_one (I : LateGraph.Range) : 1 ≤ terminal I :=
  le_add_of_nonneg_left (I.pos.le.trans I.upper)

theorem inverse_one (I : LateGraph.Range) : 1 ≤ inverse I := le_max_left _ _

theorem stretch_lower (A : Motion L E) (hA : A.f ∈ Icc I.lo I.hi)
    (α : ℝ) (b c : ℕ) (t : (A.clock α b c).Time) :
    1 ≤ inverse I * (A.stretch α b c).lam t := by
  have h : 1 ≤ I.lo⁻¹ * A.lam t := by
    rw [inv_mul_eq_div,one_le_div I.pos]
    exact hA.1.trans (A.lower t)
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (A.law.pos _ t.property).1.le)

theorem stretch_late (A : Motion L E) (hA : A.f ∈ Icc I.lo I.hi)
    (α : ℝ) (b c : ℕ) (t : (A.clock α b c).Time) (ht : (t:ℝ) ∈ (A.clock α b c).J) :
    max 1 ((A.stretch α b c).lam t) ≤ terminal I :=
  max_le (terminal_one I) ((LateIteration.stretch_limits A hA.2 α b c).2 t ht)

theorem stretch_full (A : Motion L E) (α : ℝ) (b c : ℕ) (t : (A.clock α b c).Time) :
    max 1 ((A.stretch α b c).lam t) ≤ (A.stretch α b c).maxScale :=
  max_le (A.stretch α b c).large ((A.stretch α b c).upper t)

def earlyFee (P : Moving) := 1 / (P.L * P.D)

theorem earlyFee_pos (P : Moving) : 0 < earlyFee P :=
  one_div_pos.mpr (mul_pos P.Lpos P.Dpos)

def lateFee (I : LateGraph.Range) (α : ℝ) (m : ℕ) (L : ℝ) :=
  inverse I ^ m * ((terminal I)^m)^2 * (4 * L^(2 * loss α m))

theorem lateFee_nonneg (I : LateGraph.Range) (α : ℝ) (m : ℕ) (hL : 0 < L) :
    0 ≤ lateFee I α m L := by
  have hr := zero_lt_one.trans_le (inverse_one I)
  unfold lateFee
  positivity

theorem square_late (A : Motion L E) (α : ℝ) (b c m : ℕ)
    (he : ((A.clock α b c).B^(m+1))^2 * (A.clock α b c).re ≤ (A.clock α b c).r₀)
    (t : (A.clock α b c).Time) (ht : (t:ℝ) ∈ (A.clock α b c).J) :
    let P := A.clock α b c
    jets P m t ^ 2 ≤ 4 * L^(2 * loss α m) * P.r₀ * P.r t := by
  intro P
  have hh := jet_square A.large (loss_nonneg α m) P.re_pos
    (show P.re ≤ P.r t from P.r_mono ht.1) (terminal_cap P t) he
  change (P.B^(m+1) * P.re + ((jetRatio α L)⁻¹)^(m+1) * P.r t)^2 ≤ _
  rw [LateIteration.ratio_power,add_comm]
  exact hh

theorem scales_late (A : Motion L E) (hA : A.f ∈ Icc I.lo I.hi) (α : ℝ) (b c m : ℕ)
    (he : ((A.clock α b c).B^(m+1))^2 * (A.clock α b c).re ≤ (A.clock α b c).r₀)
    (t : (A.clock α b c).Time) (ht : (t:ℝ) ∈ (A.clock α b c).J) :
    let P := A.clock α b c
    inverse I ^ m * scales (A.stretch α b c) m t ^ 2 ≤
      P.r₀ * lateFee I α m L * P.allowance t := by
  intro P
  let S := A.stretch α b c
  have hu := stretch_late A hA α b c t ht
  have hp : 0 ≤ max 1 (S.lam t) := zero_le_one.trans (le_max_left _ _)
  have hs := mul_le_mul
    (pow_le_pow_left₀ (pow_nonneg hp m) (pow_le_pow_left₀ hp hu m) 2)
    (square_late A α b c m he t ht) (sq_nonneg _) (sq_nonneg _)
  change inverse I ^ m * ((max 1 (S.lam t))^m * jets P m t)^2 ≤ _
  rw [mul_pow,P.allowance_late ht.1]
  exact (mul_le_mul_of_nonneg_left hs (pow_nonneg (zero_le_one.trans (inverse_one I)) _)).trans_eq
    (by unfold lateFee P; ring)

theorem scales_early {S : P.Stretch}
    (hR : 1 ≤ R)
    (he : (P.L * P.D * (R^m * (S.maxScale^m * P.jetCost m)^2)) * P.re ≤ 1)
    (t : P.Time) (ht : (t:ℝ) ∈ P.I) :
    R^m * scales S m t ^ 2 ≤ earlyFee P * P.allowance t := by
  have hm := (jets_early P m t ht)
  have hp := zero_le_one.trans hR
  have hs : scales S m t ≤ S.maxScale^m * P.jetCost m * P.re := by
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le S.large (S.upper t)) m) hm (jets_pos P m t).le (pow_nonneg S.nonneg _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scales_pos ..).le hs 2)
    (pow_nonneg hp _)).trans ?_
  rw [P.allowance_early ht.2,earlyFee,one_div,← div_eq_inv_mul,
    le_div_iff₀ (mul_pos P.Lpos P.Dpos)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right he P.re_pos.le).trans_eq (one_mul _))

theorem early_small (I : LateGraph.Range) (hd : 0 < d) (α E : ℝ) (b c m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi → d ≤ A.c₀ →
      let P := A.clock α b c
      (P.B^(m+1))^2 * P.re ≤ P.r₀ ∧
      ∀ t : P.Time, (t:ℝ) ∈ P.I → inverse I ^ m * scales (A.stretch α b c) m t ^ 2 ≤
        earlyFee P * P.allowance t := by
  have h₁ := (((I.bound_q (E := E)).pow c).pow (m+1)).pow 2
  have h₂ := (I.bound_L (E := E)).mul (I.bound_q.pow (WeightedStep.earlyExp E b))
  have h₃ := ((I.bound_scale (E := E) α b c).pow m).mul (I.bound_jet α b c m)
  have h₄ := (I.bound_const (pow_nonneg (zero_le_one.trans (inverse_one I)) m)).mul (h₃.pow 2)
  filter_upwards [fade hd h₁ α b c,fade hd (h₂.mul h₄) α b c] with l ha hb A hA hd'
  have hr : (A.clock α b c).r₀ ≤ 1 :=
    (div_le_one (pow_pos A.positive 78)).mpr (one_le_pow₀ A.large)
  exact ⟨(ha A hA hd').2,scales_early (inverse_one I) ((hb A hA hd').2.trans hr)⟩

def profile (P : Moving) (l : ℝ) (t : P.Time) := epsilon l ^ 2 + P.allowance t
def extended (P : Moving) (m : ℕ) (l : ℝ) (t : P.Time) := epsilon l ^ 2 + jets P m t

theorem profile_nonneg (P : Moving) (l : ℝ) (t : P.Time) :
    0 ≤ profile P l t := add_nonneg (sq_nonneg _) (P.allowance_pos _).le

theorem profile_le (P : Moving) (l : ℝ) (m : ℕ) (t : P.Time) :
    profile P l t ≤ extended P m l t :=
  add_le_add le_rfl ((P.allowance_le_w m t).trans (jets_le ..))

theorem extended_le (P : Moving) (l : ℝ) (m : ℕ) (t : P.Time) :
    P.w m t ≤ extended P m l t := (jets_le ..).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem shear_early {Bhat : C(P.Time,ℝ)} {M : ℝ} (hM : ‖Bhat‖ ≤ M)
    (hj : P.jetCost m * P.re ≤ epsilon l ^ 2)
    (hc : (P.L * P.D * (M * 2 * P.jetCost m)) * epsilon l ^ 2 ≤ 1)
    (t : P.Time) (ht : (t:ℝ) ∈ P.I) :
    ‖Bhat t‖ * extended P m l t * P.w m t ≤ earlyFee P * P.allowance t := by
  have hM₀ := (norm_nonneg _).trans hM
  have hu := (jets_early P m t ht).trans hj
  have hz : extended P m l t ≤ 2 * epsilon l ^ 2 := by
    unfold extended
    linarith only [hu]
  have h₀ := (P.w_pos m t).le.trans (extended_le P l m t)
  refine (mul_le_mul (mul_le_mul ((Bhat.norm_coe_le_norm t).trans hM) hz h₀ hM₀)
    ((jets_le P m t).trans (jets_early P m t ht)) (P.w_pos ..).le (by positivity)).trans ?_
  rw [P.allowance_early ht.2,earlyFee,one_div,← div_eq_inv_mul,
    le_div_iff₀ (mul_pos P.Lpos P.Dpos)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right hc P.re_pos.le).trans_eq (one_mul _))

theorem shear_late {Bhat : C(P.Time,ℝ)} {Λ : ℝ} (t : P.Time)
    (hM : ‖Bhat t‖ * (1 + 4 * Λ) ≤ 1/P.L)
    (hj : P.jetCost m * epsilon l ^ 2 ≤ P.r₀)
    (hs : jets P m t ^ 2 ≤ 4 * Λ * P.r₀ * P.allowance t) :
    ‖Bhat t‖ * extended P m l t * P.w m t ≤ P.r₀ * (1/P.L) * P.allowance t := by
  have he : extended P m l t * P.w m t ≤ (1 + 4 * Λ) * (P.r₀ * P.allowance t) := by
    rw [extended,add_mul,add_mul,one_mul]
    have h₁ := mul_le_mul_of_nonneg_left (P.w_le (le_refl m) t) (sq_nonneg (epsilon l))
    have h₂ := mul_le_mul_of_nonneg_left (jets_le P m t) (jets_pos P m t).le
    exact add_le_add (h₁.trans ((by ring :
        epsilon l^2 * (P.jetCost m * P.allowance t) =
          P.jetCost m * epsilon l^2 * P.allowance t).trans_le
        (mul_le_mul_of_nonneg_right hj (P.allowance_pos _).le)))
      (h₂.trans ((sq _).symm.trans_le (hs.trans_eq (mul_assoc ..))))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hM (mul_nonneg P.rpos.le (P.allowance_pos _).le)).trans_eq
    (by ring)

theorem terminal_shear (α : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      (q l ^ (-(1/2):ℝ) + epsilon l ^ 2) * (1 + 4 * nextScale l ^ (2 * loss α m)) ≤
        1 / nextScale l := by
  filter_upwards [tendsto_next.eventually_ge_atTop 1,eps_small zero_lt_one (1/2),
    (polynomial_little_o (2 * loss α m + 1) (by norm_num : (0:ℝ)<1/2)).def
      (by norm_num : (0:ℝ)<1/10)] with l hL he hq
  have hl := zero_lt_one.trans_le hL
  have hp := q_pos l
  have h₀ : epsilon l ^ 2 ≤ q l ^ (-(1/2):ℝ) := by
    rw [Real.rpow_neg hp.le,← one_div,le_div_iff₀ (by positivity),mul_comm,sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (epsilon_pos _).le).trans
      ((one_mul _).trans_le (eps_one l hL))
  have h₁ := Real.one_le_rpow hL (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (loss_nonneg α m))
  have h₂ : 1 + 4 * nextScale l ^ (2 * loss α m) ≤ 5 * nextScale l ^ (2 * loss α m) := by
    linarith only [h₁]
  have h₃ : q l ^ (-(1/2):ℝ) + epsilon l ^ 2 ≤ 2 * q l ^ (-(1/2):ℝ) := by
    linarith only [h₀]
  refine (mul_le_mul h₃ h₂ (by positivity) (by positivity)).trans ?_
  change ‖nextScale l ^ (2 * loss α m + 1)‖ ≤ (1/10:ℝ) * ‖q l ^ (1/2:ℝ)‖ at hq
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_add_one hl.ne'] at hq
  rw [Real.rpow_neg hp.le,le_div_iff₀ hl]
  calc
    _ = 10 * (nextScale l ^ (2 * loss α m) * nextScale l) / q l ^ (1/2:ℝ) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hq])

theorem shear_bound (A : Motion (nextScale l) E) (α : ℝ) (b c : ℕ)
    (Bhat : C(Icc A.s 0,ℝ))
    (he : ‖A.shearPath-Bhat‖ ≤ epsilon l ^ 2) :
    ‖Bhat‖ ≤ q l ^ ⌈E⌉₊ + 1 ∧
    ∀ t : (A.clock α b c).Time, (t:ℝ) ∈ (A.clock α b c).J →
      ‖Bhat t‖ ≤ q l ^ (-(1/2):ℝ) + epsilon l ^ 2 := by
  have hn := eps_one l A.large
  constructor
  · have h := _root_.norm_sub_le A.shearPath (A.shearPath - Bhat)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add A.shear_bound (he.trans (pow_le_one₀ (epsilon_pos _).le hn)))
  intro t ht
  have hh := _root_.norm_sub_le (A.shearPath t) (A.shearPath t - Bhat t)
  rw [sub_sub_cancel] at hh
  have hs₀ : ‖A.shearPath t - Bhat t‖ ≤ epsilon l ^ 2 :=
    ((A.shearPath - Bhat).norm_coe_le_norm t).trans he
  refine hh.trans (add_le_add ?_ hs₀)
  change ‖A.B t‖ ≤ _
  rw [Real.norm_of_nonneg (A.law.pos t t.property).2.le]
  have hs : -FirstScale.duration A.c₀ A.f (nextScale l) ≤ t.val := ht.1
  have h := A.law.terminal t ⟨by linarith only [hs,A.time_pos],ht.2⟩
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans h

theorem shear_small (I : LateGraph.Range) (hd : 0 < d) (α E : ℝ) (b c m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi → d ≤ A.c₀ →
      let P := A.clock α b c
      ∀ Bhat : C(Icc A.s 0,ℝ), ‖A.shearPath - Bhat‖ ≤ epsilon l ^ 2 →
        (∀ t : P.Time, (t:ℝ) ∈ P.I → ‖Bhat t‖ * extended P m l t * P.w m t ≤
          earlyFee P * P.allowance t) ∧
        (∀ t : P.Time, (t:ℝ) ∈ P.J → ‖Bhat t‖ * extended P m l t * P.w m t ≤
          P.r₀ * (1/P.L) * P.allowance t) := by
  have hj := I.bound_jet (E := E) α b c m
  have hM := ((I.bound_q (E := E)).pow ⌈E⌉₊).add (I.bound_const zero_le_one)
  have h₁ := (I.bound_L (E := E)).mul (I.bound_q.pow (WeightedStep.earlyExp E b))
  have h₂ := (hM.mul (I.bound_const (by norm_num : (0:ℝ) ≤ 2))).mul hj
  filter_upwards [fade hd hj α b c,decay_square (h₁.mul h₂) zero_lt_one,
    decay_start hj α b c,terminal_shear α m,early_small I hd α E b c m]
    with l he hi hv ht hs A hA hd' P Bhat hb
  obtain ⟨hB,hB'⟩ := shear_bound A α b c Bhat hb
  refine ⟨shear_early (P := P) (Bhat := Bhat) hB (he A hA hd').1 (hi A hA),
    fun t hh => ?_⟩
  have hx := (mul_le_mul_of_nonneg_right (hB' t hh)
    (show 0 ≤ 1 + 4 * nextScale l ^ (2 * loss α m) from
      add_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.rpow_nonneg A.positive.le _)))).trans ht
  refine shear_late (P := P) (Bhat := Bhat) t hx (hv A hA) ?_
  rw [P.allowance_late hh.1]
  exact square_late A α b c m (hs A hA hd').1 t hh

theorem linear_small (I : LateGraph.Range) (α E : ℝ) (b c m : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      linearPrice (A.clock α b c) m C (epsilon l ^ 2) ≤ 1 / nextScale l := by
  have hk := I.bound_const (E := E)
    (mul_nonneg (show 0 ≤ (2:ℝ)^(m+1)-1 from sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hC)
  have h := ((I.bound_source α b c m).mul hk).mul (I.bound_jet α b c m)
  filter_upwards [decay_square (h.mul I.bound_L) zero_lt_one] with l hh A hA
  rw [linearPrice,le_div_iff₀ A.positive]
  exact (le_of_eq (by ring)).trans (hh A hA)

end GsqgSingular.LateLipschitz
