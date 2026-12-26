/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyBox
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Recovery with nonzero gluing errors

The model W on the strip is only exponentially close to the pullback
of G on the central square. A bound for this separate discrepancy is
needed in addition to the energy estimate. The supremum estimates
for the initial mismatch and material residual are converted to the
physical H⁶ norm without any support-volume assumption.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales

variable {α b m R M A C δ : ℝ} {f g q G W : Field} {O : Cut.Rotation}
    {w : Word} {n : ℕ}

/-- Linearity for ordinary smooth functions on the plane. The scaled
coordinate fields need not have the original period lattice. -/
theorem jet_add_plane (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (δ : ℝ)
    (hw : w.length ≤ n) : jet δ w (f+g) = jet δ w f + jet δ w g := by
  induction w using List.reverseRecOn generalizing n f g with
  | nil => rfl
  | append_singleton w i ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hd (p : Field) (hp : ContDiff ℝ (n+1 : ℕ) p) :
          ContDiff ℝ n (step δ i p) :=
        (hp.fderiv_right (m := n) (by simp)).clm_apply contDiff_const
      have ha : step δ i (f+g) = step δ i f + step δ i g := by
        funext x
        rw [step, fderiv_add (hf.differentiable (by simp) x)
          (hg.differentiable (by simp) x)]
        rfl
      rw [jet_snoc, jet_snoc, jet_snoc, ha, ih (hd _ hf) (hd _ hg) (by simpa using hw)]

theorem frame_contDiff (hf : FinReg 6 f) (δ : ℝ) (O : Cut.Rotation) :
    ContDiff ℝ (4:ℕ) (frame δ O f) :=
  (hf.mono (by decide : 4 ≤ 6)).1.comp (δ • O).contDiff

/-- Error bound with the separate gluing discrepancy from gb:gcenter. -/
theorem glued_error (hq : SmoothPeriodic q) (hG : FinReg 6 G) (hW : ContDiff ℝ (4:ℕ) W)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hM : 256 ≤ M)
    (he : size δ (q-G) ≤ Real.exp (-20 * M))
    (hO : ∀ y, PV.radius (O y) = PV.radius y)
    {x : Point} (hw : w.length ≤ 4)
    (hglue : |jet 1 w (frame δ O G - W) x| ≤ Real.exp (-100*M)) :
    |jet 1 w (frame δ O q - W) x| ≤ Real.exp (-19*M) := by
  have hq' := frame_contDiff (FinReg.of_smooth hq 6) δ O
  have hG' := frame_contDiff hG δ O
  have h := frame_error hq hG hδ h₁ hO (W := frame δ O G) (x := x) EventuallyEq.rfl hw
  rw [← sub_add_sub_cancel (frame δ O q) (frame δ O G) W,
    jet_add_plane (f := frame δ O q - frame δ O G) (g := frame δ O G - W)
      (hq'.sub hG') (hG'.sub hW) 1 hw, Pi.add_apply]
  have hex : 257 ≤ Real.exp M := (by linarith : 257 ≤ M+1).trans (Real.add_one_le_exp _)
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 256 * Real.exp (-20*M) + Real.exp (-20*M) :=
      add_le_add (h.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
        (hglue.trans (Real.exp_le_exp.mpr (by linarith)))
    _ = 257 * Real.exp (-20*M) := by ring
    _ ≤ Real.exp M * Real.exp (-20*M) :=
      mul_le_mul_of_nonneg_right hex (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem glued_box (hq : SmoothPeriodic q) (hG : FinReg 6 G) (hW : ContDiff ℝ (4:ℕ) W)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hM : 256 ≤ M)
    (hR : 0 ≤ R) (hRM : R ≤ Real.exp M)
    (he : size δ (q-G) ≤ Real.exp (-20 * M))
    (hO : ∀ y, PV.radius (O y) = PV.radius y)
    (hglue : ∀ x ∈ box R, |frame δ O G x - W x| ≤ Real.exp (-100*M)) :
    √(∫ x in box R, (frame δ O q x - W x)^2) < Real.exp (-M) / 2 := by
  have hc : Continuous (frame δ O q - W) :=
    ((frame_contDiff (FinReg.of_smooth hq 6) δ O).sub hW).continuous
  have hi := integral_box hR (Real.exp_pos (-19*M)).le hc
    (fun x hx => glued_error hq hG hW hδ h₁ hM he hO (w := []) (x := x)
      (by decide) (hglue x hx))
  have hm : 4 < Real.exp (17*M) :=
    (show 4 < 17*M+1 by linarith).trans_le (Real.add_one_le_exp _)
  apply hi.trans_lt
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),
    show 2*R*Real.exp (-19*M)*2 = 4*(R*Real.exp (-19*M)) by ring]
  calc
    _ ≤ 4 * (Real.exp M * Real.exp (-19*M)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hRM (Real.exp_pos _).le) (by norm_num)
    _ < Real.exp (17*M) * (Real.exp M * Real.exp (-19*M)) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem glued_integrated (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (hm : 2 ≤ m) (i : ℕ)
    (hq : SmoothPeriodic q) (hG : FinReg 6 G) (hW : ContDiff ℝ (4:ℕ) W)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hO : ∀ y, PV.radius (O y) = PV.radius y)
    (he : size δ (q-G) ≤ Real.exp (-20 * Q b (i+1) ^ m))
    (hglue : ∀ x ∈ box (testRadius α b i),
      |frame δ O G x - W x| ≤ Real.exp (-100 * Q b (i+1) ^ m)) :
    √(∫ x in box (testRadius α b i), (frame δ O q x - W x)^2) <
      Real.exp (-(Q b (i+1) ^ m)) / 2 :=
  glued_box hq hG hW hδ h₁ (large_budget hb hm _) (Real.sqrt_nonneg _)
    (testRadius_le hα hu hb (by linarith) i) he hO hglue


open LocalComparison

theorem words_bound (n : ℕ) : (words n).card + 1 ≤ 2^(n+1) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, pow_succ]
    have hu := (Finset.card_union_le ((words n).image (List.cons false))
      ((words n).image (List.cons true))).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)
    have hi := (Finset.card_insert_le ([] : Word) _).trans (Nat.succ_le_succ hu)
    omega

/-- Conversion of a scaled supremum estimate over the whole period
to the H⁶ norm with unnormalized area. -/
theorem size_le_sup (hδ : 0 < δ) (hf : FinReg 6 f) (hA : 0 ≤ A) (hb : SupBound δ 6 f A) :
    size δ f ≤ 128 * δ⁻¹ * A := by
  have hn : ((indices 6).card : ℝ) ≤ 256 := by
    have h₁ : (indices 6).card ≤ (words 6).card := Finset.card_image_le
    have h₂ := words_bound 6
    exact_mod_cast (show (indices 6).card ≤ 256 by norm_num at h₂; omega)
  have h (w : Word) (hw : w ∈ indices 6) : mass (jet δ w f) ≤ (8*A)^2 := by
    have hw' := indices_length hw
    have hm : √(mass (jet δ w f)) ≤ 2 * π * A :=
      integral_box Real.pi_pos.le hA (hf.jet_cont δ hw') (fun x _ => hb w hw' x)
    have hm' := hm.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hA :
      2*π*A ≤ 8*A)
    exact (Real.sqrt_le_iff.mp hm').2
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [size, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [energy]
  exact (div_le_div_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))) (sq_nonneg _)).trans_eq
      (by ring)

theorem small_size (hδ : 0 < δ) (hM : 256 ≤ M) (hcost : δ⁻¹ ≤ Real.exp M)
    (hf : FinReg 6 f) (h : SupBound δ 6 f (Real.exp (-80*M))) :
    size δ f ≤ Real.exp (-40*M) := by
  have hx : 128 ≤ Real.exp (39*M) :=
    (show 128 ≤ 39*M+1 by linarith).trans (Real.add_one_le_exp _)
  exact (size_le_sup hδ hf (Real.exp_pos _).le h).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul hx hcost (by positivity) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring))

theorem width_cost (hb : 40 ≤ b) (hc : C+1 ≤ b) (hm : 2 ≤ m)
    (i : ℕ) {g : ℝ} (hg₀ : 0 < g) (hg : g ≤ Real.exp (C*L b i)) :
    0 < Scales.w b i / g ∧ (Scales.w b i / g)⁻¹ ≤ Real.exp (Q b (i+1)^m) := by
  refine ⟨div_pos (Scales.w_pos _ _) hg₀,?_⟩
  have hb' : 0 < b := by linarith
  have hL := (one_lt_L hb' i).le
  have hlog : b ≤ Real.log (L b i) := by
    rw [log_L]
    exact le_mul_of_one_le_left hb'.le (one_le_pow₀ (by norm_num))
  have hq : L b i ≤ Q b i := by
    unfold Q
    exact (Real.log_le_iff_le_exp (L_pos b i)).mp (by nlinarith)
  have hp := ((Q_strictMono hb').monotone (Nat.le_succ i))
  have hC : C+1 ≤ Q b (i+1) := by
    apply hc.trans
    apply le_trans _ hp
    unfold Q
    exact (show b ≤ (Real.log (L b i))^2+1 by nlinarith).trans (Real.add_one_le_exp _)
  rw [inv_div, div_eq_mul_inv, Scales.w, ← Real.exp_neg, neg_neg]
  apply (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ (C+1)*L b i := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (Real.rpow_le_self_of_one_le hL (by norm_num))
    _ ≤ Q b (i+1) * Q b (i+1) :=
      mul_le_mul hC (hq.trans hp) (L_pos _ _).le (Q_pos _ _).le
    _ = Q b (i+1) ^ (2:ℝ) := by rw [Real.rpow_two, sq]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_Q _ _) hm

theorem initial_glue (hM : 0 ≤ M) (hq : SmoothPeriodic q) (hG : FinReg 8 G)
    (h : SupBound δ 8 (G-q) (Real.exp (-90*M))) :
    SupBound δ 6 (q-G) (Real.exp (-80*M)) := by
  have hq' := FinReg.of_smooth hq 8
  intro w hw x
  have hw' : w.length ≤ 8 := by omega
  have hi := h w (by omega) x
  rw [hG.sub_jet hq' δ hw', Pi.sub_apply, abs_sub_comm] at hi
  rw [hq'.sub_jet hG δ hw', Pi.sub_apply]
  exact hi.trans (Real.exp_le_exp.mpr (by linarith))

theorem test_square_subset (hα : 1 < α) (hu : α < 2) (b : ℝ) (i : ℕ) :
    box (testRadius α b i) ⊆ box (2 * Real.exp (α / 100 * √(L b i))) := by
  have hα' : 0 < α := by linarith
  have hD := Real.one_le_exp (show 0 ≤ α / 100 * √(L b i) by positivity)
  have hd : 0 ≤ 1-(α-1)/20 := by linarith
  have h : testRadius α b i ≤ 2 * Real.exp (α / 100 * √(L b i)) := by
    refine (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_rpow hD hd))).trans ?_
    exact (Real.rpow_le_self_of_one_le hD (by linarith : 1-(α-1)/20 ≤ 1)).trans
      (by linarith)
  exact Icc_subset_Icc ⟨neg_le_neg h,neg_le_neg h⟩ ⟨h,h⟩

theorem physical_factor (hα : 1 < α) (hu : α < 2)
    {w g H : ℝ} (hw : 0 < w) (hg : 0 < g) (hR : 0 < R) (hH : 0 ≤ H)
    (hgr : g ≤ 2*R) :
    factor α (H * (w/R)^α) (w/g) = H * (g/R)^α ∧
    factor α (H * (w/R)^α) (w/g) ≤ 4*H := by
  have hf : factor α (H * (w/R)^α) (w/g) = H * (g/R)^α := by
    rw [factor, Real.rpow_neg (by positivity), mul_assoc, ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity),
      show w / R / (w / g) = g / R by field_simp]
  refine ⟨hf,hf.trans_le ?_⟩
  have hx := Real.rpow_le_rpow (div_pos hg hR).le ((div_le_iff₀ hR).mpr hgr)
    (by linarith : 0 ≤ α)
  have hy := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu.le
  rw [Real.rpow_two] at hy
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (hx.trans (by linarith)) hH

end GsqgSingular.GlobalEnergy
