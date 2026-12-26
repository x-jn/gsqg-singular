/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueFrame
public import GsqgSingular.BareGlueInteraction

@[expose] public section

/-!
# Local-to-global transfer of the residual

Ordinary plane derivatives are needed on the central box alone.
On its complement the true physical jets are those of the bare
residual. The transfer on the box loses at most 2^n.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.BareGlue
open GlobalEnergy (Word SupBound FinReg step jet jet_snoc frame)
open MovingFrame
open EarlyEnergy (jet_reg step_reg jet_smul jet_add)

variable {R δ A B : ℝ} {n : ℕ} {w : Word} {f g : Field} {e x z : Point}

theorem PlaneBound.on_box (h : PlaneBound n f A) (hc : ContDiff ℝ n f) (R : ℝ) :
    JetBound R n f A := by
  intro w hw y _
  rw [congrFun (EarlyEnergy.jet_vectors hc hw) _, ← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ w.length f y).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => (PV.norm_le_radius _).trans_eq (vectors_radius w i)))).trans (h _ hw _))

/-- Contracting one derivative against a vector of sup norm at most
one costs at most the sum of the two coordinate estimates. -/
theorem directional_bound (hf : ContDiff ℝ (n+1 : ℕ) f)
    (ha : ∀ w : Word, w.length = n+1 → |jet 1 w f x| ≤ A)
    (hz : ‖z‖ ≤ 1) (hw : w.length = n) :
    |jet 1 w (fun y => fderiv ℝ f y z) x| ≤ 2*A := by
  have h : (fun y => fderiv ℝ f y z) = z.1 • step 1 false f + z.2 • step 1 true f := by
    funext y
    rw [EnergyUnique.gradient_components]
    simp [step,GlobalEnergy.axis]
  have h₁ := step_reg hf false
  have h₂ := step_reg hf true
  have ha₁ : ContDiff ℝ n (z.1 • step 1 false f) := contDiff_const.mul h₁
  have ha₂ : ContDiff ℝ n (z.2 • step 1 true f) := contDiff_const.mul h₂
  rw [h,jet_add ha₁ ha₂ hw.le,jet_smul h₁ hw.le,
    jet_smul h₂ hw.le,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,two_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,← Real.norm_eq_abs z.1,← Real.norm_eq_abs z.2,← jet_snoc,← jet_snoc]
  exact add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) ((norm_fst_le z).trans hz)).trans
      (ha _ (by simp [hw])))
    ((mul_le_of_le_one_left (abs_nonneg _) ((norm_snd_le z).trans hz)).trans
      (ha _ (by simp [hw])))

theorem test_bound (hf : ContDiff ℝ n f)
    (ha : ∀ w : Word, w.length = n → |jet 1 w f x| ≤ A)
    (v : Fin n → Point) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n f x v| ≤ 2^n*A := by
  induction n generalizing f A with
  | zero =>
    simpa only [iteratedFDeriv_zero_apply,pow_zero,one_mul,jet] using ha [] rfl
  | succ n ih =>
    let g := fun y => fderiv ℝ f y (v (Fin.last n))
    have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hg : ContDiff ℝ n g := hd.clm_apply contDiff_const
    have ht := ih hg (A := 2*A)
      (fun _ hw => directional_bound hf ha (hv (Fin.last n)) hw)
      (Fin.init v) (fun i => hv i.castSucc)
    rw [iteratedFDeriv_succ_apply_right, pow_succ, mul_assoc]
    unfold g at ht
    rw [iteratedFDeriv_clm_apply_const_apply hd (by simp)] at ht
    exact ht

theorem jet_inverse (hδ : 0 < δ) (he : dot e e = 1) (hf : ContDiff ℝ n f)
    (hw : w.length ≤ n) (x : Point) :
    jet δ w f x = iteratedFDeriv ℝ w.length (frame δ (rotation e) f) (toPlane δ e x)
      (fun i => transpose e (EarlyEnergy.vectors w i)) := by
  rw [congrFun (jet_vectors hf δ hw) x]
  change _ = iteratedFDeriv ℝ w.length (f ∘ toPhysical δ e) (toPlane δ e x) _
  rw [(toPhysical δ e).iteratedFDeriv_comp_right hf _ (by exact_mod_cast hw),
    toPhysical_plane hδ he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,toPhysical,
    mat_smul,rotation_transpose he]

theorem JetBound.physical (ha : JetBound R n (frame δ (rotation e) f) A)
    (hδ : 0 < δ) (he : dot e e = 1) (hf : ContDiff ℝ n f) (hA : 0 ≤ A)
    (hw : w.length ≤ n) (hx : ‖toPlane δ e x‖ ≤ R) :
    |jet δ w f x| ≤ 2^n*A := by
  have hc : ContDiff ℝ w.length (frame δ (rotation e) f) :=
    (hf.of_le (by exact_mod_cast hw)).comp (toPhysical δ e).contDiff
  rw [jet_inverse hδ he hf hw]
  exact (test_bound hc (fun l hl => ha l (hl.le.trans hw) _ hx) _
    (fun i => (PV.norm_le_radius _).trans_eq
      ((RecoveryEnergy.transpose_radius he _).trans (vectors_radius w i)))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hA)

theorem transfer (hδ : 0 < δ) (he : dot e e = 1) (hf : FinReg n f) (hA : 0 ≤ A)
    (hin : JetBound R n (frame δ (rotation e) f) A)
    (hout : SupBound δ n g B)
    (hmatch : ∀ x ∈ cell, R < ‖toPlane δ e x‖ → f =ᶠ[𝓝 x] g) :
    SupBound δ n f (max (2^n*A) B) := by
  intro w hw x
  obtain ⟨z,hz,k,hk⟩ := Quotient.exists_cell x
  rw [hk,hf.jet_per δ hw]
  rcases le_or_gt ‖toPlane δ e z‖ R with h|h
  · exact le_max_of_le_left (hin.physical hδ he hf.1 hA hw h)
  rw [GlobalEnergy.jet_local (hmatch z hz h)]
  exact le_max_of_le_right (hout w hw z)

theorem frame_bound (he : dot e e = 1) (hf : FinReg n f)
    (ha : SupBound δ n f A) (hA : 0 ≤ A) (R : ℝ) :
    JetBound R n (frame δ (rotation e) f) (2^n*A) := by
  intro w hw x _
  exact (GlobalEnergy.frame_bound hf ha (RecoveryEnergy.frame_radius he) hw x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hA)

/-- Convert a bound on spatial Fréchet derivatives of the local wave
into ordered derivatives on a prescribed square. -/
theorem on_box_of_iterated (hc : ContDiff ℝ n f)
    (h : ∀ j ≤ n, ∀ x ∈ GlobalEnergy.box R, ‖iteratedFDeriv ℝ j f x‖ ≤ A) :
    JetBound R n f A := by
  intro w hw x hx
  rw [congrFun (EarlyEnergy.jet_vectors hc hw) _, ← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ w.length f x).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => (PV.norm_le_radius _).trans_eq (vectors_radius w i)))).trans
      (h _ hw _ (box_norm hx)))

end GsqgSingular.BareGlue
