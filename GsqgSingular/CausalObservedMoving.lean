/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedPrefix
public import GsqgSingular.OldFieldScale
public import GsqgSingular.GlobalEnergyBox
public import GsqgSingular.TrialGap

@[expose] public section

/-!
# The comparison test in the packet coordinates

Neither the packet nor its pullback has to be periodic. The localized
gradient is differentiated only at the centre of the common plateau.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution MovingFrame Scales FrameChain
open OldField (mat_smul_apply radius_rotation radius_transpose norm_transpose)

variable {α b m A a t r d δ R ε : ℝ} {i : ℕ} {q f W : Field} {e : Point}

def physical (δ : ℝ) (e : Point) (W : Field) : Field := W ∘ (δ⁻¹ • transpose e : MovingFrame.Mat)

theorem physical_scaled (hδ : 0 < δ) (he : dot e e = 1) (W : Field) :
    physical δ e W ∘ (δ • rotation e : MovingFrame.Mat) = W := by
  funext z
  simp only [physical,Function.comp_apply,mat_smul_apply,map_smul,transpose_rotation he,
    smul_inv_smul₀ hδ.ne']

theorem physical_flat (hδ : 0 < δ) (he : dot e e = 1)
    (hz : ∀ z, radius z ≤ 1/2 → W z = 1) :
    ∀ x, radius x ≤ δ/2 → physical δ e W x = 1 := by
  intro x hx
  apply hz
  rw [mat_smul_apply,radius_smul,abs_of_pos (inv_pos.mpr hδ),radius_transpose he,
      inv_mul_le_iff₀ hδ]
  linarith only [hx]

theorem physical_derivative (hδ : 0 < δ) (he : dot e e = 1)
    (hW : Differentiable ℝ W) (hb : ∀ z, ‖fderiv ℝ W z‖ ≤ A) (x : Point) :
    δ * ‖fderiv ℝ (physical δ e W) x‖ ≤ 2*A := by
  let P := δ⁻¹ • transpose e
  have hA := (norm_nonneg _).trans (hb (P x))
  have hp : ‖P‖ ≤ δ⁻¹ * 2 := by
    unfold P
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hδ).le]
    exact mul_le_mul_of_nonneg_left (norm_transpose he) (inv_pos.mpr hδ).le
  rw [physical, fderiv_comp x (hW (P x)) P.differentiableAt, P.fderiv]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb _) hp (norm_nonneg _) hA)) hδ.le).trans_eq ?_
  field_simp

theorem core_subset_box (R : ℝ) : core R ⊆ GlobalEnergy.box R := by
  intro z hz
  have hn := (norm_le_radius z).trans (show radius z ≤ R from hz)
  have hx : |z.1| ≤ R := (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le z).trans hn)
  have hy : |z.2| ≤ R := (Real.norm_eq_abs _).symm.le.trans ((norm_snd_le z).trans hn)
  exact ⟨⟨(abs_le.mp hx).1,(abs_le.mp hy).1⟩,⟨(abs_le.mp hx).2,(abs_le.mp hy).2⟩⟩

theorem physical_discrepancy (hδ : 0 < δ) (he : dot e e = 1)
    (hq : Continuous q) (hW : Continuous W)
    (herr : Real.sqrt (∫ z in GlobalEnergy.box R, (q (TrialGap.axes e δ z) - W z)^2) ≤ ε) :
    (∫ y in core (R * δ), (q y - physical δ e W y)^2) ≤ (δ*ε)^2 := by
  let g := fun y => (q y - physical δ e W y)^2
  let F := fun z => (q (TrialGap.axes e δ z) - W z)^2
  have hi : IntegrableOn F (GlobalEnergy.box R) :=
    (((hq.comp (TrialGap.axes e δ).continuous).sub hW).pow 2).continuousOn.integrableOn_compact
      (show IsCompact (GlobalEnergy.box R) from isCompact_Icc)
  have hf : (∫ z in core R, F z) ≤ ε^2 :=
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => core_subset_box R hx)).trans
      (Real.sqrt_le_iff.mp herr).2
  have hmem (z : Point) : (δ • rotation e) z ∈ core (R*δ) ↔ z ∈ core R := by
    change radius ((δ • rotation e) z) ≤ R*δ ↔ radius z ≤ R
    rw [mat_smul_apply,radius_smul,abs_of_pos hδ,radius_rotation he,
      mul_comm R, mul_le_mul_iff_right₀ hδ]
  have heq (z : Point) :
      (core (R*δ)).indicator g ((δ • rotation e) z) = (core R).indicator F z := by
    by_cases hz : z ∈ core R
    · rw [indicator_of_mem ((hmem z).mpr hz),indicator_of_mem hz]
      unfold g F
      rw [show physical δ e W ((δ • rotation e) z) = W z from congrFun (physical_scaled hδ he W) z]
      rfl
    · rw [indicator_of_notMem (mt (hmem z).mp hz),indicator_of_notMem hz]
  have hx := OldField.integral_dilate hδ he ((core (R*δ)).indicator g)
  simp_rw [heq] at hx
  rw [integral_indicator (core_measurable R),integral_indicator (core_measurable (R*δ)),
    smul_eq_mul] at hx
  rw [mul_pow]
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hδ)).mp (hx.symm.le.trans hf)

/-- Dilation at the centre for a flat, possibly nonperiodic comparison. -/
theorem square_at_scale (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : 0 < d)
    (he : dot e e = 1) (hW : ContDiff ℝ 1 W) (hval : ∀ z, W z ∈ Icc 0 1)
    (hz : ∀ z, radius z ≤ 1/2 → W z = 1) :
    fderiv ℝ (squareVelocity α (δ*d) (transpose e) (physical δ e W)) 0 =
      δ^(-α) • (rotation e).comp
        ((fderiv ℝ (squareVelocity α d (ContinuousLinearMap.id ℝ Point) W) 0).comp (transpose e)) := by
  let f := physical δ e W
  let L := δ • rotation e
  let P := δ⁻¹ • transpose e
  let V := squareVelocity α (δ*d) (transpose e) f
  let U := squareVelocity α d (ContinuousLinearMap.id ℝ Point) W
  have hf : ContDiff ℝ 1 f := hW.comp P.contDiff
  have hh : P ∘ (V ∘ L) = δ^(-α) • U := by
    have hs := OldField.scaled_square ha hu hδ hd he hf
    change OldField.scaled δ e 0 V = δ^(-α) • squareVelocity α d (ContinuousLinearMap.id ℝ Point) (f ∘ L) at hs
    rw [show f ∘ L = W from physical_scaled hδ he W] at hs
    exact (show P ∘ (V ∘ L) = OldField.scaled δ e 0 V from by
      funext x
      simp [OldField.scaled,V,L,P]).trans hs
  have hv : DifferentiableAt ℝ V 0 :=
    square_at_zero ha hu (by positivity : 0 < δ/2) (mul_pos hδ hd)
      (radius_transpose he) hf.continuous.measurable (fun _ => hval _) (physical_flat hδ he hz)
  have hu' : DifferentiableAt ℝ U 0 :=
    square_at_zero ha hu (by norm_num : (0:ℝ) < 1/2) hd (fun _ => rfl)
      hW.continuous.measurable hval hz
  have hj : DifferentiableAt ℝ V (L 0) := by rw [map_zero]; exact hv
  have heq := congrArg (fun G : Point → Point => fderiv ℝ G 0) hh
  rw [fderiv_comp 0 P.differentiableAt (hj.comp 0 L.differentiableAt), P.fderiv,
    fderiv_comp 0 hj L.differentiableAt,L.fderiv,map_zero,fderiv_const_smul hu'] at heq
  change fderiv ℝ V 0 = δ^(-α) • (rotation e).comp ((fderiv ℝ U 0).comp (transpose e))
  apply ContinuousLinearMap.ext
  intro z
  have h := congrArg (fun D : MovingFrame.Mat => rotation e (D (transpose e z))) heq
  simp only [P,L,ContinuousLinearMap.comp_apply,mat_smul_apply,map_smul,rotation_transpose he,
    smul_inv_smul₀ hδ.ne'] at h
  exact h

theorem compares_of_moving (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (ht : t ∈ Icc 0 (T b)) (y : Stage b) (w : Wave) (hq : Continuous q)
    (hW : ContDiff ℝ 1 W) (hval : ∀ z, W z ∈ Icc 0 1)
    (hz : ∀ z, radius z ≤ 1/2 → W z = 1) (hder : ∀ z, ‖fderiv ℝ W z‖ ≤ A)
    (herr : Real.sqrt (∫ z in GlobalEnergy.box (GlobalEnergy.testRadius α b i),
      (q (TrialGap.axes (y.F.e t) δ z) - W z)^2) ≤ accuracy m b i)
    (hA : w.A t = fderiv ℝ (squareVelocity α (cutoff α b i)
      (ContinuousLinearMap.id ℝ Point) W) 0)
    (hν : y.speed α i t = a * δ^(-α)) :
    Compares α b m (2*A) δ i q a (increment α i y w t) := by
  have he := y.F.unit t ht
  have hdiff := hW.differentiable (by simp)
  refine ⟨physical δ (y.F.e t) W, transpose (y.F.e t),radius_transpose he,
    hdiff.comp (δ⁻¹ • transpose (y.F.e t)).differentiable,
    fun _ => hval _, physical_flat hδ he hz, physical_derivative hδ he hdiff hder,
    physical_discrepancy hδ he hq hW.continuous herr,?_⟩
  rw [increment,hν,hA,square_at_scale ha hu hδ (cutoff_pos _ _ _) he hW hval hz,
    mul_smul]

end GsqgSingular.Causal.Observed
