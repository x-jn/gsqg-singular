/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldScale
public import GsqgSingular.OldFieldWindowKernel

@[expose] public section

/-!
# Uncut plane comparison at arbitrary plateau positions

The observation point can move horizontally. The profile used for the
comparison need not be periodic in either coordinate. The physical
velocity on the left is the Fourier velocity on the torus.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open PV Synthesis MovingFrame
open PV.Convolution (correction_integrable correction_eq_physical physicalKernel_eq
  exteriorVelocity radius_le_twice)

variable {α A a R ε δ : ℝ} {e x : Point} {f g : Field} {S : Set Point}

/-- The common plateau margin in the preceding coordinates. -/
def Flat (f : Field) (x : Point) : Prop :=
  ∀ y : Point, radius (y-x) ≤ 1/4 → f y = f x

private theorem plane_identity (ha : 1 < α) (hb : α < 2) (hf : Measurable f)
    (hA : ∀ z, |f z| ≤ A) (h : ∀ z, radius z ≤ 2*small → f (x-z) = f x) :
    Integrable (compensated α f x) ∧ planeVelocity α f x = safe α f x := by
  let K : Point → Point := fun z => (localK α false z,localK α true z)
  have hk (i : Bool) : Integrable (localK α i) ∧ ∫ z, localK α i z = 0 :=
    correction_integrable ha hb zero_lt_one small_pos identity_radius i
  have hi : Integrable K := (hk false).1.prodMk (hk true).1
  have h0 : (∫ z, K z) = 0 :=
    Prod.ext ((fst_integral hi).trans (hk false).2) ((snd_integral hi).trans (hk true).2)
  have hφ : Integrable (fun z => f (x-z) • K z) :=
    hi.bdd_smul A (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).le.trans (hA _))
  have he (z : Point) :
      PV.coefficient α • compensated α f x z = f (x-z) • K z - f x • K z := by
    rw [compensated,smul_comm,← sub_smul]
    by_cases hz : radius z ≤ 2*small
    · rw [h z hz,sub_self,zero_smul,zero_smul]
    have hc (i) : localK α i z =
        PV.coefficient α * PV.Convolution.component i (kernel α z) :=
      ((correction_eq_physical α small_pos identity_radius i (lt_of_not_ge hz)).eq_of_nhds).trans
        (physicalKernel_eq α i z)
    have hK : K z = PV.coefficient α • kernel α z := Prod.ext (hc false) (hc true)
    rw [hK]
  have ht : Integrable (fun z => PV.coefficient α • compensated α f x z) := by
    simp_rw [he]
    exact hφ.sub (hi.smul (f x))
  refine ⟨(integrable_fun_smul_iff (coefficient_neg ha hb).ne _).mp ht,?_⟩
  rw [planeVelocity,← integral_smul]
  simp_rw [he]
  have h₁ := integral_sub hφ (hi.smul (f x))
  simp only [Pi.smul_apply] at h₁
  rw [h₁, integral_smul, h0,smul_zero,sub_zero]
  apply Prod.ext
  · rw [fst_integral hφ]
    simp only [safe,exteriorVelocity,K,localK,Prod.smul_fst,smul_eq_mul,mul_comm]
  · rw [snd_integral hφ]
    simp only [safe,exteriorVelocity,K,localK,Prod.smul_snd,smul_eq_mul,mul_comm]

theorem Flat.plane (h : Flat f x) (ha : 1 < α) (hb : α < 2) (hf : Measurable f)
    (hA : ∀ z, |f z| ≤ A) :
    (∀ᶠ y in 𝓝 x, Integrable (compensated α f y)) ∧
      planeVelocity α f =ᶠ[𝓝 x] safe α f := by
  have he : ∀ᶠ y in 𝓝 x, Integrable (compensated α f y) ∧ planeVelocity α f y = safe α f y := by
    filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 1/16 by norm_num)] with y hy
    rw [Metric.mem_ball,dist_eq_norm] at hy
    apply plane_identity ha hb hf hA
    intro z hz
    refine (h (y-z) ?_).trans (h y ?_).symm
    · refine (radius_le_twice _).trans ?_
      rw [show y-z-x = y-x-z by abel]
      unfold small at hz
      linarith only [hy,hz,norm_sub_le (y-x) z,norm_le_radius z]
    · exact (radius_le_twice _).trans (by linarith)
  exact ⟨he.mono fun _ h' => h'.1,he.mono fun _ h' => h'.2⟩

theorem Flat.smooth (h : Flat f x) (ha : 1 < α) (hb : α < 2) (hf : Measurable f)
    (hA : ∀ z, |f z| ≤ A) :
    ContDiffAt ℝ ∞ (planeVelocity α f) x :=
  (safe_smooth ha hf hA).contDiffAt.congr_of_eventuallyEq (h.plane ha hb hf hA).2

theorem plane_estimate (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A R ε f g S x}, Window A R ε f g S x → 1 ≤ R → Flat f x → Flat g x →
      ‖planeVelocity α f x - planeVelocity α g x‖ ≤ C * (2*ε + 2*A*farMass α R) ∧
      ‖fderiv ℝ (planeVelocity α f) x - fderiv ℝ (planeVelocity α g) x‖ ≤
        C * (2*ε + 2*A*farMass α R) := by
  obtain ⟨C,hC,h⟩ := safe_estimate ha
  refine ⟨C,hC,fun {A R ε f g S x} w hR hf hg => ?_⟩
  have h₁ := (hf.plane ha hb w.measurable_f w.left).2
  have h₂ := (hg.plane ha hb w.measurable_g w.right).2
  rw [h₁.eq_of_nhds,h₂.eq_of_nhds,h₁.fderiv_eq,h₂.fderiv_eq]
  exact h w hR

/-- Dilation, including the amplitude of the transported strip. -/
theorem scaled_amplitude (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (he : dot e e = 1) (hf : SmoothPeriodic f) (a : ℝ) :
    scaled δ e 0 (a • velocity α f) =
      (a * δ^(-α)) • planeVelocity α (f ∘ ⇑(δ • rotation e : Mat)) := by
  funext x
  have h : scaled δ e 0 (a • velocity α f) x = a • scaled δ e 0 (velocity α f) x := by
    simp only [scaled,show ∀ z : Point, (0 : Mat) z = 0 from fun _ => rfl,sub_zero,
      Pi.smul_apply,map_smul]
  rw [h,(scaled_velocity ha hb hδ he hf x).2,smul_smul,Pi.smul_apply]

theorem physical_estimate (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A R ε δ a : ℝ} {e x : Point} {f g : Field} {S : Set Point},
      0 < δ → 0 ≤ a → dot e e = 1 → SmoothPeriodic f →
      let q := f ∘ ⇑(δ • rotation e : Mat)
      Window A R ε q g S x → 1 ≤ R → Flat q x → Flat g x →
      let ν := a * δ^(-α)
      let U := scaled δ e 0 (a • velocity α f)
      let W := ν • planeVelocity α g
      let E := ν * (C * (2*ε + 2*A*farMass α R))
      ‖U x - W x‖ ≤ E ∧ ‖fderiv ℝ U x - fderiv ℝ W x‖ ≤ E := by
  obtain ⟨C,hC,h⟩ := plane_estimate ha hb
  refine ⟨C,hC,?_⟩
  intro A R ε δ a e x f g S hδ ha' he hf q w hR hq hg ν U W E
  have hν : 0 ≤ ν := mul_nonneg ha' (Real.rpow_nonneg hδ.le _)
  have hU : U = ν • planeVelocity α q := scaled_amplitude ha hb hδ he hf a
  obtain ⟨h₀,h₁⟩ := h w hR hq hg
  rw [hU]
  unfold W
  constructor
  · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left h₀ hν
  · rw [fderiv_const_smul_field,fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply,
      ← smul_sub ν (fderiv ℝ (planeVelocity α q) x) (fderiv ℝ (planeVelocity α g) x),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left h₁ hν

theorem comparison_tail (α : ℝ) {d : ℝ} (hd : 0 < d) :
    farMass α (Real.sqrt d / 4) =
      (2*Real.pi / ((4:ℝ)^(1-α)*(α-1))) * d ^ ((1-α)/2) := by
  rw [farMass,Real.div_rpow (Real.sqrt_nonneg _) (by norm_num),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hd.le,show (1/2:ℝ)*(1-α) = (1-α)/2 by ring]
  rw [div_mul_eq_div_div]
  ring

end GsqgSingular.OldField
end
