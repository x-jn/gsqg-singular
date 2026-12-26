/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialBarrier
public import GsqgSingular.TrialYoung
public import GsqgSingular.GlobalEnergy

@[expose] public section

/-!
# Strict physical margins on the test rectangle and all coordinate derivatives

Shorter words use their own powers of the width. Reversing words accounts
for the two conventions for ordering coordinate derivatives.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b δ m β D M : ℝ} {i j : ℕ} {q G W : Field} {e : Point}

theorem jet_differential (v : List Bool) (f : Field) :
    GlobalEnergy.jet 1 v.reverse f = differential v f := by
  induction v generalizing f with
  | nil => rfl
  | cons d v ih =>
    have hd : GlobalEnergy.step 1 d f = fun x => fderiv ℝ f x (Spatial.dir d) := by
      funext x
      cases d <;> simp [GlobalEnergy.step, GlobalEnergy.axis, Spatial.dir]
    rw [List.reverse_cons, GlobalEnergy.jet_snoc, hd, ih, differential]

theorem scaled_differential (hq : SmoothPeriodic q) (hδ : 0 < δ) (v : List Bool) (x : Point) :
    |GlobalEnergy.jet δ v.reverse q x| = δ ^ v.length * |differential v q x| := by
  rw [GlobalEnergy.jet_scale hq, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hδ.le _), List.length_reverse, jet_differential]

def JetMargin (δ : ℝ) (q : Field) (A : ℝ) : Prop :=
  ∀ v : List Bool, v.length ≤ 4 → ∀ x, δ ^ v.length * |differential v q x| < A / 2

theorem jet_margin (hq : SmoothPeriodic q) (hδ : 0 < δ)
    (hD : β+3 ≤ D)
    (h : ∀ v : GlobalEnergy.Word, v.length ≤ 4 → ∀ x,
      |GlobalEnergy.jet δ v q x| < Q b j ^ (β+3) / 2) :
    JetMargin δ q (Q b j ^ D) := by
  intro v hv x
  rw [← scaled_differential hq hδ]
  have hbound := Real.rpow_le_rpow_of_exponent_le (one_le_Q b j) hD
  exact (h v.reverse (by simpa) x).trans_le (by gcongr)

theorem JetMargin.uniform {A : ℝ} (h : JetMargin δ q A)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (v : List Bool) (hv : v.length ≤ 4) (x : Point) :
    δ ^ 4 * |differential v q x| < A / 2 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le h₁ hv) (abs_nonneg _)).trans_lt
    (h v hv x)

theorem test_lower (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (i : ℕ) :
    2 ≤ GlobalEnergy.testRadius α b i := by
  have he : (6:ℝ)^8 ≤ Real.exp 40 := by
    rw [show (40:ℝ) = (8:ℕ) * (5:ℝ) by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp 5]) _
  have hl : (1000:ℝ)^2 ≤ L b i := by
    refine (show (1000:ℝ)^2 ≤ 6^8 by norm_num).trans (he.trans ?_)
    have hle := (L_strictMono (by linarith : 0 < b)).monotone (Nat.zero_le i)
    rw [L_zero] at hle
    exact (Real.exp_le_exp.mpr hb).trans hle
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1000)] at hs
  have hx : 10 ≤ α / 100 * √(L b i) :=
    (show (10:ℝ) ≤ (1 / 100) * 1000 by norm_num).trans
      (mul_le_mul (by linarith) hs (by norm_num) (by linarith))
  have hy : 3 ≤ α / 100 * √(L b i) * (1 - (α-1)/20) :=
    (show (3:ℝ) ≤ 10 * (1/2) by norm_num).trans
      (mul_le_mul hx (by linarith) (by norm_num) (by linarith))
  unfold GlobalEnergy.testRadius
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have h0 : (2:ℝ)^2 ≤ Real.exp (α / 100 * √(L b i) * (1 - (α-1)/20)) :=
    (by linarith : (2:ℝ)^2 ≤ α / 100 * √(L b i) * (1 - (α-1)/20) + 1).trans (Real.add_one_le_exp _)
  exact (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)).symm.trans_le (Real.sqrt_le_sqrt h0)

theorem test_subset {R : ℝ} (hR : 2 ≤ R) :
    TrialGap.test ⊆ GlobalEnergy.box R := by
  rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
  change -1 ≤ x at hx
  change x ≤ 1 at hx'
  change 3/2 ≤ y at hy
  change y ≤ 2 at hy'
  exact ⟨⟨show -R ≤ x by linarith, show -R ≤ y by linarith⟩,
    ⟨show x ≤ R by linarith, show y ≤ R by linarith⟩⟩

def discrepancy (δ : ℝ) (e : Point) (q W : Field) (R : ℝ) : ℝ :=
  √(∫ x in GlobalEnergy.box R, (q (TrialGap.axes e δ x) - W x)^2)

theorem rectangle_of_integrated {R : ℝ} (hR : 2 ≤ R) (hM : 256 ≤ M)
    (hq : Continuous q) (hW : Continuous W) (hz : ∀ x ∈ TrialGap.test, W x = 0)
    (h : discrepancy δ e q W R < Real.exp (-M) / 2) :
    (∫ x in TrialGap.test, q (TrialGap.axes e δ x)^2) < 1/16 := by
  let F := fun x => (q (TrialGap.axes e δ x) - W x)^2
  have hc : Continuous F := ((hq.comp (TrialGap.axes e δ).continuous).sub hW).pow 2
  have hi : IntegrableOn F (GlobalEnergy.box R) := hc.continuousOn.integrableOn_compact
    (show IsCompact (GlobalEnergy.box R) from isCompact_Icc)
  have he : (∫ x in TrialGap.test, q (TrialGap.axes e δ x)^2) = ∫ x in TrialGap.test, F x := by
    refine setIntegral_congr_fun TrialGap.test_compact.measurableSet ?_
    intro x hx
    change _ = (q (TrialGap.axes e δ x) - W x)^2
    rw [hz x hx, sub_zero]
  rw [he]
  refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => test_subset hR hx)).trans_lt ?_
  have hp : 0 ≤ ∫ x in GlobalEnergy.box R, F x :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hexp : Real.exp (-M) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith : 2 ≤ M+1).trans (Real.add_one_le_exp M))
  have hs : (√(∫ x in GlobalEnergy.box R, F x)) < 1/4 :=
    h.trans_le (by linarith)
  nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (∫ x in GlobalEnergy.box R, F x)]

theorem frame_radius (he : MovingFrame.dot e e = 1) (z : Point) :
    PV.radius (MovingFrame.rotation e z) = PV.radius z := by
  rw [PV.radius, PV.radius, MovingFrame.rotation_apply]
  congr 1
  simp only [PV.sqLen]
  unfold MovingFrame.dot at he
  linear_combination (z.1^2 + z.2^2) * he

theorem gap_glued (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (hm : 2 ≤ m) (i : ℕ)
    (hq : SmoothPeriodic q) (hG : GlobalEnergy.FinReg 6 G) (hW : ContDiff ℝ (4:ℕ) W)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (he : MovingFrame.dot e e = 1)
    (herr : GlobalEnergy.size δ (q-G) ≤ Real.exp (-20 * Q b (i+1) ^ m))
    (hglue : ∀ x ∈ GlobalEnergy.box (GlobalEnergy.testRadius α b i),
      |G (TrialGap.axes e δ x) - W x| ≤ Real.exp (-100 * Q b (i+1) ^ m))
    (hz : ∀ x ∈ TrialGap.test, W x = 0) :
    discrepancy δ e q W (GlobalEnergy.testRadius α b i) < Real.exp (-(Q b (i+1) ^ m)) / 2 ∧
    (∫ x in TrialGap.test, q (TrialGap.axes e δ x)^2) < 1/16 := by
  have h := GlobalEnergy.glued_integrated hα hu hb hm i hq hG hW hδ h₁
    (frame_radius he) herr hglue
  exact ⟨h, rectangle_of_integrated (test_lower hα hu hb _)
    (GlobalEnergy.large_budget hb hm (i+1)) hq.1.continuous hW.continuous hz h⟩

end GsqgSingular.RecoveryEnergy
