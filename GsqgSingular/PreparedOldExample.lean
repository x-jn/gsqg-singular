/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldField

@[expose] public section

/-!
# A nonzero input with a nonzero prepared velocity

On a square of half-width 2 R the linear shear (0,a X) is admissible
with C₀ = 1 for a = D^{-(α−1)/2}/(2 R). The second component remains
strictly positive at (R,1) after preparation. This tests the actual
projection, including its zero and nonzero frequencies.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open Causal.Exterior StripTimes PacketBudget

variable {α D d R : ℝ}

def shear (a : ℝ) : Point →L[ℝ] Point :=
  (0 : Point →L[ℝ] ℝ).prod (a • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem shear_apply (a : ℝ) (z : Point) : shear a z = (0,a*z.1) := rfl

theorem shear_size (a : ℝ) (z : Point) : PV.radius (shear a z) = |a| * |z.1| := by
  simp [shear_apply,PV.radius,PV.sqLen,Real.sqrt_sq_eq_abs,abs_mul]

theorem shear_jet (a : ℝ) (i : Bool) (w : List Bool) :
    ambient (i :: w) (shear a) = fun _ =>
      if w = [] then shear a (Causal.Exterior.direction i) else 0 := by
  induction w generalizing i with
  | nil => simp [ambient]
  | cons j w ih =>
    rw [ambient,ih]
    simp

theorem shear_admissible (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hdr : d ≤ R) :
    Admissible α D 1 d R (shear (D ^ (-(α-1)/2) / (2*R))) := by
  have hr := hd.trans_le hdr
  have ha := Real.rpow_pos_of_pos hD (-(α-1)/2)
  let a := D ^ (-(α-1)/2) / (2*R)
  have ha' : 0 < a := by unfold a; positivity
  change Admissible α D 1 d R (shear a)
  refine Admissible.of_ambient hr
    (fun _ _ => (shear a).contDiff.contDiffAt) ?_ (fun _ _ => map_neg _ _) ?_
  · intro w z hz
    cases w with
    | nil =>
      simp only [ambient,shear_size,abs_of_pos ha',fieldBounds,
        List.length_nil,one_pow,Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one,div_one]
      refine (mul_le_mul_of_nonneg_left (mem_box_iff.mp hz).1 ha'.le).trans_eq ?_
      exact div_mul_cancel₀ _ (by positivity)
    | cons i w =>
      rw [shear_jet]
      cases w with
      | nil =>
        have h : |(Causal.Exterior.direction i).1| ≤ 1 := by
          cases i <;> simp [Causal.Exterior.direction]
        simp only [ite_true,shear_size,abs_of_pos ha',fieldBounds,List.length_cons,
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
    rw [(shear a).fderiv]
    simp [shear_apply]

theorem error_lt_shear (ha : 1 < α) (hu : α < 2) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, exp (-100000 * mass C l) < width α l ^ (-(α-1)/2) / 2 := by
  filter_upwards [power_absorbed 1 1 hC,box_growth (by norm_num : (0:ℝ) < 2) α,
    eventually_gt_atTop 0] with l h₁ h₂ hl
  rw [one_mul,Real.rpow_one] at h₁
  have hw : 1 ≤ width α l :=
    Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hD := width_pos α l
  have hr : width α l ^ ((α-1)/2) ≤ boxSize α l :=
    (Real.rpow_le_self_of_one_le hw (by linarith : (α-1)/2 ≤ 1)).trans
      (le_mul_of_one_le_right hD.le
        (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ) ≤ 1000)))
  have hs : exp (-100000 * mass C l) < exp (-l) := by
    rw [Real.exp_lt_exp,mass]
    linarith
  refine hs.trans_le ?_
  rw [Real.exp_neg,show -(α-1)/2 = -((α-1)/2) by ring,Real.rpow_neg hD.le,
    ← one_div,← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_right hr zero_le_two).trans (by rwa [mul_comm]))

theorem nonzero_preparation (ha : 1 < α) (hu : α < 2) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, ∃ P : Input α 1 l,
      (∀ z ∈ box (boxSize α l), coord P [] z =
        (0,width α l ^ (-(α-1)/2) / (2*boxSize α l) * z.1)) ∧
      0 < (speed C 1 1 P (boxSize α l,1)).2 := by
  filter_upwards [field_approx ha hu (by norm_num : (0:ℝ) ≤ 1) hC le_rfl 0,
    error_lt_shear ha hu hC,eventually_gt_atTop 0]
    with l hclose he hl
  let R := boxSize α l
  have hr : 0 < R := box_pos _ _
  have h₁ : 1 ≤ R := by
    have hw : 1 ≤ width α l :=
      Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    exact one_le_mul_of_one_le_of_one_le hw
      (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ) ≤ 1000))
  have had := shear_admissible α (width_pos α l) (radius_pos α 20 l) (box_large ha l)
  let P : Input α 1 l := bundle hr had
  have hp (z : Point) (hz : z ∈ box R) : coord P [] z =
      (0,width α l ^ (-(α-1)/2) / (2*R) * z.1) := bundle_coord hr had [] hz
  refine ⟨P,hp,?_⟩
  have hx : |R| ≤ boxSize α l := (abs_of_pos hr).le
  have hz : (R,1) ∈ box R := by
    rw [mem_box_iff]
    simp only [abs_of_pos hr,abs_one]
    constructor <;> linarith
  have hh := hclose P 1 zero_lt_one (Real.one_le_exp (by positivity)) [] le_rfl
    (R,1) hx (by norm_num)
  have h := ((norm_snd_le _).trans hh).trans_lt he
  rw [ambient,Prod.snd_sub,hp _ hz,Real.norm_eq_abs] at h
  have hc : width α l ^ (-(α-1)/2) / (2*R) * R = width α l ^ (-(α-1)/2) / 2 := by
    field_simp
  simp only [hc] at h
  linarith only [(abs_lt.mp h).1]

theorem active_mode {C₀ C H l lam x y : ℝ} (ha : 1 < α) (hC₀ : 1 ≤ C₀)
    (hR : 2 ≤ boxSize α l) (hN : 3 ≤ degree C l) (hΞ : 0 < cutoff α C C₀ l)
    (hl : 0 < lam) (P : Input α C₀ l) (hp : 0 < (speed C H lam P (x,y)).2) :
    ∃ n : ℤ, n ≠ 0 ∧ |lam*(grid H l).freq n| < 2*cutoff α C C₀ l ∧
      coeff C H lam P n y ≠ 0 := by
  have hd := input_data ha hC₀ hR hN P
  have hh : 0 < spacing H l lam := div_pos hl (cells_pos H l)
  have hs := plane_mixed_hasSum (φ := potential P) hd.slice hΞ hh 1 0 x y
  by_contra! h
  have hz := hs.unique (hasSum_zero.congr_fun (fun n => by
    by_cases he : n = 0
    · simp [he,mixedHat]
    have hn : sharpHat (degree C l) (cutoff α C C₀ l) (spacing H l lam)
        (evalJets (potential P)) n y = 0 := by
      by_cases ht : |lam*(grid H l).freq n| < 2*cutoff α C C₀ l
      · exact h n he ht
      · exact congrFun (grid_support (grid H l) (degree C l) hΞ lam (data P) n
          (not_lt.mp ht)) (↑y)
    simp [mixedHat,hn]))
  have hv : ((speed C H lam P (x,y)).2 : ℂ) = 0 := hz
  exact hp.ne' (Complex.ofReal_eq_zero.mp hv)

theorem nonzero_mode (ha : 1 < α) (hu : α < 2) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, ∃ P : Input α 1 l,
      0 < (speed C 1 1 P (boxSize α l,1)).2 ∧
      ∃ n : ℤ, n ≠ 0 ∧ |(grid 1 l).freq n| < 2 * cutoff α C 1 l ∧
        coeff C 1 1 P n 1 ≠ 0 := by
  filter_upwards [nonzero_preparation ha hu hC,scale_choice ha hu zero_le_one hC
    (zero_lt_one.trans_le (const_ge (le_refl 1))) 0] with l hp hs
  obtain ⟨P,_,h⟩ := hp
  refine ⟨P,h,?_⟩
  simpa only [one_mul,Complex.ofReal_one] using
    active_mode (C:=C) (H:=1) (lam:=1) (x:=boxSize α l) (y:=1)
      ha (le_refl 1) hs.1 hs.2.1 hs.2.2.1.pos zero_lt_one P h

end GsqgSingular.PreparedOld
