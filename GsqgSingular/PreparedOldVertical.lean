/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldField

@[expose] public section

/-!
# Admissible vertical variation

This second test distinguishes a true displacement from an additive
function of horizontal position. Its input is (aY,0). Hence the
vertical derivative of the prepared stream is tested near Y = 1.
-/
noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open Causal.Exterior StripTimes PacketBudget

variable {α D d R : ℝ}

def verticalShear (a : ℝ) : Point →L[ℝ] Point :=
  (a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] ℝ)

theorem verticalShear_apply (a : ℝ) (z : Point) : verticalShear a z = (a*z.2,0) := rfl

theorem verticalShear_size (a : ℝ) (z : Point) : PV.radius (verticalShear a z) = |a| * |z.2| := by
  simp [verticalShear_apply,PV.radius,PV.sqLen,Real.sqrt_sq_eq_abs,abs_mul]

theorem verticalShear_jet (a : ℝ) (i : Bool) (w : List Bool) :
    ambient (i :: w) (verticalShear a) = fun _ =>
      if w = [] then verticalShear a (Causal.Exterior.direction i) else 0 := by
  induction w generalizing i with
  | nil => simp [ambient]
  | cons j w ih =>
    rw [ambient,ih]
    simp

theorem verticalShear_admissible (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hdr : d ≤ R) :
    Admissible α D 1 d R (verticalShear (D ^ (-(α-1)/2) / (2*R))) := by
  have hr := hd.trans_le hdr
  have ha := Real.rpow_pos_of_pos hD (-(α-1)/2)
  let a := D ^ (-(α-1)/2) / (2*R)
  have ha' : 0 < a := by unfold a; positivity
  change Admissible α D 1 d R (verticalShear a)
  refine Admissible.of_ambient hr
    (fun _ _ => (verticalShear a).contDiff.contDiffAt) ?_ (fun _ _ => map_neg _ _) ?_
  · intro w z hz
    cases w with
    | nil =>
      simp only [ambient,verticalShear_size,abs_of_pos ha',fieldBounds,
        List.length_nil,one_pow,Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one,div_one]
      refine (mul_le_mul_of_nonneg_left (mem_box_iff.mp hz).2 ha'.le).trans_eq ?_
      exact div_mul_cancel₀ _ (by positivity)
    | cons i w =>
      rw [verticalShear_jet]
      cases w with
      | nil =>
        have h : |(Causal.Exterior.direction i).2| ≤ 1 := by
          cases i <;> simp [Causal.Exterior.direction]
        simp only [ite_true,verticalShear_size,abs_of_pos ha',fieldBounds,List.length_cons,
          List.length_nil,zero_add,one_pow,Nat.factorial_one,Nat.cast_one,mul_one,pow_one]
        exact (mul_le_of_le_one_right ha'.le h).trans
          (div_le_div_of_nonneg_left ha.le hd (by linarith))
      | cons j v =>
        simp only [List.cons_ne_nil,ite_false]
        have h : PV.radius 0 = 0 := by simp [PV.radius,PV.sqLen]
        rw [h]
        unfold fieldBounds
        positivity
  · intro z _
    rw [(verticalShear a).fderiv]
    simp [verticalShear_apply]


theorem vertical_error (ha : 1 < α) (hu : α < 2) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop,
      exp (-100000 * mass C l) < width α l ^ (-(α-1)/2) / (2*boxSize α l) := by
  filter_upwards [power_absorbed 1 1 hC,box_growth (by norm_num : (0:ℝ) < 2) α,
    eventually_gt_atTop 0] with l h₁ h₂ hl
  rw [one_mul,Real.rpow_one] at h₁
  have hw : 1 ≤ width α l :=
    Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hD := width_pos α l
  have hb := box_pos α l
  have hr : width α l ^ ((α-1)/2) ≤ boxSize α l :=
    (Real.rpow_le_self_of_one_le hw (by linarith : (α-1)/2 ≤ 1)).trans
      (le_mul_of_one_le_right hD.le
        (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ) ≤ 1000)))
  have hs : exp (-100000 * mass C l) < exp (-(l+l)) := by
    rw [Real.exp_lt_exp,mass]
    linarith
  refine hs.trans_le ?_
  rw [Real.exp_neg,show -(α-1)/2 = -((α-1)/2) by ring,Real.rpow_neg hD.le,
    ← one_div,← one_div,div_div,Real.exp_add]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (hr.trans (by linarith only [hb,h₂])) h₂ (by positivity) (exp_pos _).le)

theorem vertical_test (ha : 1 < α) (hu : α < 2) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, ∃ P : Input α 1 l,
      (∀ z ∈ box (boxSize α l), coord P [] z =
        (width α l ^ (-(α-1)/2) / (2*boxSize α l) * z.2,0)) ∧
      0 < (speed C 1 1 P (0,1)).1 := by
  filter_upwards [field_approx ha hu (by norm_num : (0:ℝ) ≤ 1) hC le_rfl 0,
    vertical_error ha hu hC,scale_choice ha hu (by norm_num : (0:ℝ) ≤ 1)
      hC (zero_lt_one.trans_le (const_ge (le_refl 1))) 0,eventually_gt_atTop 0]
    with l hclose he hs hl
  let R := boxSize α l
  have hr : 0 < R := box_pos _ _
  have had := verticalShear_admissible α (width_pos α l) (radius_pos α 20 l) (box_large ha l)
  let P : Input α 1 l := bundle hr had
  have hp (z : Point) (hz : z ∈ box R) : coord P [] z =
      (width α l ^ (-(α-1)/2) / (2*R) * z.2,0) := bundle_coord hr had [] hz
  refine ⟨P,hp,?_⟩
  have hz : ((0,1):Point) ∈ box R := by
    rw [mem_box_iff]
    have h : 2 ≤ R := hs.1
    simp only [abs_zero,abs_one]
    constructor <;> linarith
  have hh := hclose P 1 zero_lt_one (Real.one_le_exp (by positivity)) [] le_rfl
    (0,1) (by simpa only [abs_zero] using hr.le) (by norm_num)
  have h := ((norm_fst_le _).trans hh).trans_lt he
  rw [ambient,Prod.fst_sub,hp _ hz,mul_one,Real.norm_eq_abs] at h
  unfold R at h
  linarith only [(abs_lt.mp h).1]

end GsqgSingular.PreparedOld
