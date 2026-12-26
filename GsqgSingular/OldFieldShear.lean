/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldShearSign
public import GsqgSingular.OldFieldPlane
public import GsqgSingular.FirstProfileModes
public import GsqgSingular.GraphLevelIBP
public import GsqgSingular.GraphKernelLinear

@[expose] public section

/-!
# The full shear, including both transition bands

The absolutely compensated field agrees with the frozen shear through
both transition bands. This includes points where the scalar varies. The proof
uses the zero horizontal frequency of the full Green kernel. No
periodic limit or differentiation of a conditionally convergent
integral is required.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace GsqgSingular.OldField
open GraphLevel FirstProfile PV
open PV.Convolution (green action physicalKernel physicalKernel_eq)

variable {α e Y : ℝ} {φ : ℝ → ℝ} {f : Field} {x : Point}

theorem strip_green (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : e ≤ 1/10) (hy : |Y| ≤ 3/2) :
    let F := fun z : Point => green α z * signedDensity φ (Y-z.2)
    Integrable F ∧ (∫ z, F z) = Band.U (Band.density φ) (α-1) Y := by
  intro F
  let v := fun y => (signedDensity φ y : ℂ)
  obtain ⟨_,hv⟩ := GraphKernel.signed_profile hp
  have hs (y) (h : y ∈ Horizontal.VerticalJet.domain e) : |Y-y| ≤ 3 := by
    have hh := (band_distance he (show y ∈ bands e from h.elim Or.inr Or.inl)).2
    exact (abs_sub _ _).trans (by linarith only [hh,hy])
  have hs' (y) (h : v y ≠ 0) : |Y-y| ≤ 3 :=
    hs y (Classical.byContradiction (fun hn => h (hv.support _ hn)))
  have hi := GraphKernel.source_integrable ha hu 0 Y hv.continuous.measurable hv.bound
  have hj := (GraphKernel.source_transform ha hu 0 hv.continuous.measurable hv.bound hs').2
  have hF : F = fun z => (GraphKernel.source α 0 Y v z).re := by
    funext z
    simp [F,v,Principal.green_eq_potential ha hu,GraphKernel.source,Riesz.wave,Riesz.G]
  have hI : Integrable F GraphKernel.strip := by rw [hF]; exact hi.re
  have hJ : (∫ z, F z ∂GraphKernel.strip) = Band.U (Band.density φ) (α-1) Y := by
    rw [hF]
    refine (show (∫ z, (GraphKernel.source α 0 Y v z).re ∂GraphKernel.strip) =
      (∫ z, GraphKernel.source α 0 Y v z ∂GraphKernel.strip).re from integral_re hi).trans ?_
    unfold v
    rw [hj,GraphKernel.shear_identity ha hu hp hs,Complex.ofReal_re]
  let D := (univ : Set ℝ) ×ˢ Icc (-3:ℝ) 3
  have hD : Function.support F ⊆ D := by
    intro z hz
    have hz' : v (Y-z.2) ≠ 0 := by
      intro h
      have heq : signedDensity φ (Y-z.2) = 0 := Complex.ofReal_eq_zero.mp h
      exact hz (by simp [F,heq])
    exact ⟨trivial,abs_le.mp (by simpa using hs' _ hz')⟩
  have hμ : (volume : Measure Point).restrict D = GraphKernel.strip := by
    change ((volume : Measure ℝ).prod volume).restrict _ = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  refine ⟨(integrableOn_iff_integrable_of_support_subset hD).mp ?_,?_⟩
  · rw [IntegrableOn,hμ]
    exact hI
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := D) (f := F) (fun z hz => Classical.byContradiction fun h => hz (hD h)),hμ]
    exact hJ

theorem strip_range (hp : Band.Bump e φ) (he₀ : 0 < e) (he : e ≤ 1/10) (x : Point) :
    strip φ x ∈ Icc 0 1 := by
  have h : Admissible e univ (signedDensity φ) 0 :=
    admissible_of_bump hp he₀ he contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  have hv := (h.W_bounds (lam := 0) (t := 0) trivial x.1 x.2
    (normalized hp he).upper (normalized hp he).mass).1
  rw [W_eq_profile] at hv
  rw [strip,← zero_column hp he]
  change GraphLevel.profile (signedDensity φ) (fun y => y) x.2 ∈ Icc 0 1
  simpa only [Pi.zero_apply,add_zero] using hv

theorem strip_derivative (hp : Band.Bump e φ) (x v : Point) :
    fderiv ℝ (strip φ) x v = -signedDensity φ x.2 * v.2 := by
  have h := ((hp.b_deriv x.2).hasFDerivAt.comp x hasFDerivAt_snd).fderiv
  rw [show strip φ = Band.b φ ∘ Prod.snd from rfl,h]
  simp [signedDensity,mul_comm]

theorem physical_action {B : ℝ} (ha : 1 < α) (hu : α < 2)
    (hf : ContDiff ℝ 1 f) (hv : ∀ z, f z ∈ Icc 0 1)
    (hd : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (x : Point) :
    Integrable (compensated α f x) ∧
    (∀ i, Integrable (fun z => physicalKernel α i z * (f (x-z)-f x))) ∧
    planeVelocity α f x =
      (action (physicalKernel α false) f x, action (physicalKernel α true) f x) := by
  have hk (i) : Integrable (fun z => physicalKernel α i z * (f (x-z)-f x)) :=
    Principal.compensation (PV.Convolution.scaled_bound (χ := 1) (B := 0)
      ha hu zero_lt_one contDiff_const (fun _ => rfl)
      (fun _ => by simp) (fun _ => by simp) i) hf hv hd x
  let K : Point → Point := fun z =>
    (physicalKernel α false z * (f (x-z)-f x),physicalKernel α true z * (f (x-z)-f x))
  have hK : Integrable K := (hk false).prodMk (hk true)
  have he : (fun z => PV.coefficient α • compensated α f x z) = K := by
    funext z
    ext <;> simp only [K,compensated,physicalKernel_eq,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,PV.Convolution.component,Bool.false_eq_true,ite_false,ite_true] <;> ring
  have hi : Integrable (fun z => PV.coefficient α • compensated α f x z) := he.symm ▸ hK
  refine ⟨(integrable_fun_smul_iff (coefficient_neg ha hu).ne _).mp hi,hk,?_⟩
  rw [planeVelocity,← integral_smul,he]
  exact Prod.ext (fst_integral hK) (snd_integral hK)

theorem plane_strip (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he₀ : 0 < e) (he : e ≤ 1/10) (x : Point) (hy : |x.2| ≤ 3/2) :
    Integrable (compensated α (strip φ) x) ∧
      planeVelocity α (strip φ) x = (Band.U (Band.density φ) (α-1) x.2,0) := by
  obtain ⟨B,hB,hp'⟩ := density_bounds hp he
  have hd (z) : ‖fderiv ℝ (strip φ) z‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_bound _ hB.le (fun v => ?_)
    rw [strip_derivative hp,norm_mul,norm_neg,Real.norm_eq_abs (signedDensity _ _)]
    exact mul_le_mul (hp' _) (norm_snd_le _) (norm_nonneg _) hB.le
  have hreg : ContDiff ℝ 1 (strip φ) := (hp.b_smooth.comp contDiff_snd).of_le (by simp)
  have hv := strip_range hp he₀ he
  obtain ⟨hi,hk,hv'⟩ := physical_action ha hu hreg hv hd x
  obtain ⟨hI,hU⟩ := strip_green ha hu hp he hy
  have hD : (fun z : Point => ((1 : Field)*green α) z *
      fderiv ℝ (strip φ) (x-z) (GlobalEnergy.axis (!false))) =
      (fun z => -(green α z * signedDensity φ (x.2-z.2))) := by
    funext z
    simp [strip_derivative hp,GlobalEnergy.axis]
  have hX : (fun z : Point => ((1 : Field)*green α) z *
      fderiv ℝ (strip φ) (x-z) (GlobalEnergy.axis (!true))) = (fun _ => (0 : ℝ)) := by
    funext z
    simp [strip_derivative hp,GlobalEnergy.axis]
  have hy' := Principal.action_eq (χ := 1) ha contDiff_const (fun _ => by simp) hreg
    hv x false (by rw [hD]; exact hI.neg) (hk false)
  have hx' := Principal.action_eq (χ := 1) ha contDiff_const (fun _ => by simp) hreg
    hv x true (by rw [hX]; exact integrable_zero _ _ _) (hk true)
  refine ⟨hi,?_⟩
  rw [hv',physicalKernel,physicalKernel,hy',hx',hD,hX,integral_neg,hU]
  simp

theorem shear_frozen_field (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he₀ : 0 < e) (he : e ≤ 1/10) (hy : |Y| ≤ 1/2) :
    shearField α (strip φ) Y = Band.U (Band.density φ) (α-1) Y := by
  let x : Point := (0,Y)
  have hf : Flat (strip φ) x := by
    intro z hz
    have hh := (norm_snd_le (z-x)).trans ((norm_le_radius _).trans hz)
    rw [Real.norm_eq_abs,Prod.snd_sub] at hh
    change |z.2-Y| ≤ 1/4 at hh
    exact (hp.plateau he (show |z.2| ≤ 1-e by
      linarith only [hy,hh,he,abs_sub_abs_le_abs_sub z.2 Y])).trans
      (hp.plateau he (y := Y) (by linarith)).symm
  have hs := strip_shear hp he
  have hx := (hf.plane ha hu hs.measurable hs.bound).2.eq_of_nhds
  change (safe α (strip φ) x).1 = _
  rw [← hx,(plane_strip ha hu hp he₀ he x (by change |Y| ≤ _; linarith)).2]

end GsqgSingular.OldField
end
