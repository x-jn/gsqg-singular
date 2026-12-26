/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSchur
public import GsqgSingular.RieszGraphIdentity

@[expose] public section

/-!
# The scalar horizontal block on the periodic vertical L² space
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open GraphLevel (signedDensity)
open Band (Bump)

variable {α L δ k ε : ℝ} {φ : ℝ → ℝ}

theorem ring_mul_exists {b : ℝ → ℂ} (hb : Continuous b) (L : ℝ) :
    ∃ T : RingSpace L →L[ℂ] RingSpace L, ∀ f : RingSpace L,
      (T f : ℝ → ℂ) =ᵐ[ringMeasure L] fun z => b z * f z := by
  obtain ⟨M,hM⟩ := (show IsCompact (segment L) from isCompact_Icc).exists_bound_of_continuousOn
    hb.continuousOn
  have h (f : RingSpace L) : ∀ᵐ z ∂ringMeasure L, ‖b z * f z‖ ≤ M*‖f z‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=-(L/2)) (b:=L/2))] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
  have hi (f : RingSpace L) := (Lp.memLp f).of_le_mul
    (hb.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) (h f)
  let T := fun f => (hi f).toLp (fun z => b z * f z)
  have ht (f : RingSpace L) : (T f : ℝ → ℂ) =ᵐ[ringMeasure L] fun z => b z * f z :=
    (hi f).coeFn_toLp
  let S : RingSpace L →ₗ[ℂ] RingSpace L := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [ht (f+g),Lp.coeFn_add (T f) (T g),Lp.coeFn_add f g,ht f,ht g]
        with z h₁ h₂ h₃ h₄ h₅
      rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,mul_add]
    map_smul' := by
      intro c f
      rw [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [ht (c • f),Lp.coeFn_smul c (T f),Lp.coeFn_smul c f,ht f]
        with z h₁ h₂ h₃ h₄
      rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  refine ⟨S.mkContinuous M ?_,ht⟩
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht f,h f] with z hz he
  change ‖T f z‖ ≤ _
  rwa [hz]

theorem profileMode_congr {f g : ℝ → ℂ} (he : f =ᵐ[ringMeasure L] g) (α k t : ℝ) :
    profileMode α L k f t = profileMode α L k g t :=
  integral_congr_ae (he.mono fun _ hz => congrArg (_ * ·) hz)

theorem convolution_exists (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k) :
    ∃ T : RingSpace L →L[ℂ] RingSpace L, ‖T‖ ≤ k^(α-2) ∧ ∀ f : RingSpace L,
      (T f : ℝ → ℂ) =ᵐ[ringMeasure L] profileMode α L k f := by
  have hi (f : RingSpace L) := profileMode_L2 ha hu hL hk (Lp.memLp f)
  let T := fun f => (hi f).1.toLp (profileMode α L k f)
  have ht (f : RingSpace L) : (T f : ℝ → ℂ) =ᵐ[ringMeasure L] profileMode α L k f :=
    (hi f).1.coeFn_toLp
  let S : RingSpace L →ₗ[ℂ] RingSpace L := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [ht (f+g),Lp.coeFn_add (T f) (T g),ht f,ht g,
        (schur_integrable ha hu hL hk (Lp.memLp f)).prod_right_ae,
        (schur_integrable ha hu hL hk (Lp.memLp g)).prod_right_ae]
        with t h₁ h₂ h₃ h₄ hf hg
      rw [h₁,h₂,Pi.add_apply,h₃,h₄,profileMode_congr (Lp.coeFn_add f g)]
      unfold profileMode
      rw [← integral_add hf hg]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)
    map_smul' := by
      intro c f
      rw [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [ht (c • f),Lp.coeFn_smul c (T f),ht f] with t h₁ h₂ h₃
      rw [h₁,h₂,Pi.smul_apply,h₃,profileMode_congr (Lp.coeFn_smul c f),smul_eq_mul]
      unfold profileMode
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _) }
  have hs (f : RingSpace L) : ‖S f‖ ≤ k^(α-2)*‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,← ring_square (ringMeasure L) (S f),← ring_square (ringMeasure L) f]
    have he := integral_congr_ae ((ht f).mono fun x hx =>
      congrArg (fun t : ℂ => ‖t‖^2) hx)
    exact he.trans_le (hi f).2
  exact ⟨S.mkContinuous _ hs,ContinuousLinearMap.opNorm_le_bound _ (by positivity) hs,ht⟩

def ScalarRepresentation (φ : ℝ → ℝ) (α L k : ℝ) (S : RingSpace L →L[ℂ] RingSpace L) : Prop :=
  ∀ f : RingSpace L, ∀ᵐ t ∂ringMeasure L,
    S f t = Complex.I * (k:ℂ) * ((signedDensity φ t:ℂ) * profileMode α L k f t -
      (shear φ α L t:ℂ)*f t)

theorem scalar_exists (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L=2*π) (he : ε ≤ 1/10) (p : Bump ε φ) (hk : 0 < k) :
    ∃ S : RingSpace L →L[ℂ] RingSpace L, ScalarRepresentation φ α L k S := by
  obtain ⟨G,_,hG⟩ := convolution_exists ha hu (by linarith : 0 < L) hk
  obtain ⟨A,hA⟩ := ring_mul_exists
    (Complex.continuous_ofReal.comp (GraphLevel.signedDensity_smooth p).continuous) L
  obtain ⟨B,hB⟩ := ring_mul_exists
    (Complex.continuous_ofReal.comp (shear_smooth ha hu hL hδ hper he p).continuous) L
  let c := Complex.I * (k:ℂ)
  refine ⟨c • (A.comp G - B),fun f => ?_⟩
  filter_upwards [Lp.coeFn_smul c (A (G f)-B f),Lp.coeFn_sub (A (G f)) (B f),hA (G f),
    hB f,hG f] with z h₁ h₂ h₃ h₄ h₅
  change (c • (A (G f)-B f)) z = _
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,h₅]
  rfl

end GsqgSingular.Riesz
