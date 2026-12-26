/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyRecovery

@[expose] public section

/-!
# Integrated error on the growing square

The test square is in the plane of local coordinates. Neither the
period lattice nor injectivity of the pullback on this square enters
the integral estimate. Equality with the auxiliary profile on the
closed square itself suffices.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales

variable {α b m R M δ : ℝ} {O : Cut.Rotation} {q G W f : Field}

def box (R : ℝ) : Set Point := Icc (-R,-R) (R,R)

theorem volume_box (hR : 0 ≤ R) : volume.real (box R) = (2*R)^2 := by
  rw [measureReal_def, box, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (neg_le_self hR))]
  ring

theorem integral_box {A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hf : Continuous f)
    (hb : ∀ x ∈ box R, |f x| ≤ A) :
    √(∫ x in box R, f x^2) ≤ 2*R*A := by
  have hi : (∫ x in box R, f x ^ 2) ≤ ∫ _ in box R, A ^ 2 :=
    setIntegral_mono_on ((hf.pow 2).continuousOn.integrableOn_compact
      (show IsCompact (box R) from isCompact_Icc))
      (continuousOn_const.integrableOn_compact (show IsCompact (box R) from isCompact_Icc))
      (show MeasurableSet (box R) from measurableSet_Icc)
      (fun x hx => sq_le_sq.mpr ((hb x hx).trans (le_abs_self _)))
  rw [setIntegral_const, volume_box hR, smul_eq_mul, ← mul_pow] at hi
  exact (Real.sqrt_le_sqrt hi).trans_eq (Real.sqrt_sq (by positivity))

/-- No regularity is assumed on W off the test square. -/
theorem box_error (hq : SmoothPeriodic q) (hG : FinReg 6 G)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hR : 0 ≤ R)
    (hl : EqOn (frame δ O G) W (box R)) :
    √(∫ x in box R, (frame δ O q x - W x)^2) ≤ 2*R*(16*size δ (q-G)) := by
  let e := frame δ O (q-G)
  have he := (FinReg.of_smooth hq 6).sub hG
  have hc : Continuous e := he.cont.comp (δ • O).continuous
  have hi : (∫ x in box R, (frame δ O q x - W x)^2) = ∫ x in box R, e x^2 := by
    refine setIntegral_congr_fun (show MeasurableSet (box R) from measurableSet_Icc) ?_
    intro x hx
    change (frame δ O q x - W x)^2 = e x^2
    rw [← hl hx]
    rfl
  rw [hi]
  exact integral_box hR (mul_nonneg (by norm_num) (size_nonneg _ _)) hc
    (fun x _ => embedding_finite_reg he hδ h₁ [] (by decide) (δ • O x))

theorem box_improvement (hq : SmoothPeriodic q) (hG : FinReg 6 G)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hM : 256 ≤ M)
    (hR : 0 ≤ R) (hRM : R ≤ Real.exp M)
    (he : size δ (q-G) ≤ Real.exp (-20*M))
    (hl : EqOn (frame δ O G) W (box R)) :
    √(∫ x in box R, (frame δ O q x - W x)^2) < Real.exp (-M) / 2 := by
  have hs := box_error hq hG hδ h₁ hR hl
  have hm : 64 < Real.exp (18*M) :=
    (show 64 < 18*M+1 by linarith).trans_le (Real.add_one_le_exp _)
  apply hs.trans_lt
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),
    show 2*R*(16*size δ (q-G))*2 = 64*(R*size δ (q-G)) by ring]
  have hi := mul_le_mul hRM he (size_nonneg _ _) (Real.exp_pos _).le
  calc
    _ ≤ 64 * (Real.exp M * Real.exp (-20*M)) :=
      mul_le_mul_of_nonneg_left hi (by norm_num)
    _ < Real.exp (18*M) * (Real.exp M * Real.exp (-20*M)) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring


/-- The radius √d at layer i+1, in the scale convention
Lᵢ₊₁ = Lᵢ^(5/4). -/
def testRadius (α b : ℝ) (i : ℕ) : ℝ :=
  √(Real.exp (α / 100 * √(L b i)) ^ (1-(α-1)/20))

theorem testRadius_le (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (hm : 1 ≤ m) (i : ℕ) :
    testRadius α b i ≤ Real.exp (Q b (i+1) ^ m) := by
  have hb' : 0 < b := by linarith
  have hL := (one_lt_L hb' i).le
  have hlog : 1 ≤ Real.log (L b i) := by
    rw [log_L]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hq : L b i ≤ Q b i := by
    unfold Q
    exact (Real.log_le_iff_le_exp (L_pos b i)).mp (by nlinarith)
  have hM : L b i ≤ Q b (i+1) ^ m :=
    (hq.trans ((Q_strictMono hb').monotone (Nat.le_succ i))).trans
      (Real.self_le_rpow_of_one_le (one_le_Q _ _) hm)
  have hα' : 0 < α := by linarith
  have hR : 0 ≤ α / 100 * √(L b i) := by positivity
  have hD := Real.one_le_exp hR
  have hd : 0 ≤ 1-(α-1)/20 := by linarith
  unfold testRadius
  apply (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_rpow hD hd))).trans
  apply (Real.rpow_le_self_of_one_le hD (by linarith : 1-(α-1)/20 ≤ 1)).trans
  apply Real.exp_le_exp.mpr
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith : α/100 ≤ 1)).trans
    ((Real.sqrt_le_self_iff.mpr (Or.inr hL)).trans hM)

theorem integrated_recovery (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (hm : 2 ≤ m) (i : ℕ)
    (hq : SmoothPeriodic q) (hG : FinReg 6 G)
    (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (he : size δ (q-G) ≤ Real.exp (-20 * Q b (i+1) ^ m))
    (hl : EqOn (frame δ O G) W (box (testRadius α b i))) :
    √(∫ x in box (testRadius α b i), (frame δ O q x - W x)^2) <
      Real.exp (-(Q b (i+1) ^ m)) / 2 :=
  box_improvement hq hG hδ h₁ (large_budget hb hm _) (Real.sqrt_nonneg _)
    (testRadius_le hα hu hb (by linarith) i) he hl

end GsqgSingular.GlobalEnergy
