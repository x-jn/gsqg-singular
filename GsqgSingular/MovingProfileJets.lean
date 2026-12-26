/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTerms
public import GsqgSingular.TrialInitialJets

@[expose] public section

/-!
# From coordinate derivatives to the trial jet bounds

This conversion uses finite regularity throughout. The factor 2 per
derivative accounts for the maximum norm on physical coordinates.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile
open GlobalEnergy (axis step jet Word)
open EarlyEnergy (Cb)
open TrialInitial (Bounded)

variable {k m : ℕ} {B C : ℝ} {J : ℕ → ℝ} {f g : Field} {z : Point}

theorem linear_bound (A : Point →L[ℝ] ℝ) (hb : 0 ≤ B)
    (h : ∀ i, ‖A (axis i)‖ ≤ B) : ‖A‖ ≤ 2*B := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have he : A v = v.1 • A (axis false) + v.2 • A (axis true) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [axis]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le v) (h false) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (h true) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem op_bound (hf : ContDiff ℝ k f) (hB : 0 ≤ B)
    (h : ∀ w : Word, w.length = k → |jet 1 w f z| ≤ B) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ 2^k * B := by
  induction k generalizing f with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact h [] rfl
  | succ k ih =>
    have hd (i : Bool) : ‖iteratedFDeriv ℝ k (step 1 i f) z‖ ≤ 2^k * B := by
      apply ih (EarlyEnergy.step_reg hf i)
      intro w hw
      rw [← GlobalEnergy.jet_snoc]
      exact h _ (by simp [hw])
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [pow_succ',mul_assoc 2 (2^k) B,mul_assoc 2 (2^k*B)]
    apply linear_bound _ (by positivity)
    intro i
    have hD : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hm := ((iteratedFDeriv ℝ k (step 1 i f) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd i) (by positivity))
    have hs : step 1 i f = fun y => fderiv ℝ f y (axis i) := by
      funext y
      rw [step,one_smul]
    rw [hs,iteratedFDeriv_clm_apply_const_apply hD (by simp)] at hm
    exact hm

theorem bounded_of_cb (hf : Cb m f B)
    (hJ : ∀ k ≤ m, 2^k * B ≤ J k) : Bounded m f J := by
  refine ⟨hf.reg,?_⟩
  intro k hk z
  exact (op_bound (hf.reg.of_le (by exact_mod_cast hk : (k:ℕ∞ω) ≤ m)) hf.nonneg
    (fun w hw => hf.bound _ (hw.le.trans hk) z)).trans (hJ _ hk)

theorem bounded_sum (hf : Cb m (f-g) B) (hg : Cb m g C)
    (hJ : ∀ k ≤ m, 2^k * (B+C) ≤ J k) : Bounded m f J := by
  apply bounded_of_cb (B := B+C) _ hJ
  rw [← sub_add_cancel f g]
  refine ⟨hf.reg.add hg.reg,add_nonneg hf.nonneg hg.nonneg,?_⟩
  intro w hw z
  rw [EarlyEnergy.jet_add hf.reg hg.reg hw,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound _ hw _) (hg.bound _ hw _))

theorem gradient_of_cb (hf : Cb m f B) (hm : 1 ≤ m) :
    ∀ z, ‖fderiv ℝ f z‖ ≤ 2*B := by
  intro z
  apply linear_bound _ hf.nonneg
  intro i
  simpa only [step,one_smul,Real.norm_eq_abs] using hf.one hm i z

theorem gradient_sum (hf : Cb m (f-g) B) (hg : Cb m g C) (hm : 1 ≤ m) :
    ∀ z, ‖fderiv ℝ f z‖ ≤ 2*(B+C) := by
  intro z
  rw [← sub_add_cancel f g,fderiv_add (hf.diff hm z) (hg.diff hm z)]
  exact (norm_add_le _ _).trans ((add_le_add (gradient_of_cb hf hm _) (gradient_of_cb hg hm _))
    |>.trans_eq (by ring))

end GsqgSingular.MovingProfile
end
