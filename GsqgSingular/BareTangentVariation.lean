/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPolar
public import GsqgSingular.OldFlowLate

@[expose] public section

/-!
# Variation of the transported vertical label

Pair one forward column with one backward column along another
trajectory. Tracelessness leaves only the difference of the coefficient
matrices. The forward and backward scale factors cancel pointwise.
-/

noncomputable section
open Set Filter MeasureTheory
namespace GsqgSingular.BareTangent
open OldFlow (Selected LinearPath CommonGrowth normE normE_nonneg)
open MovingFrame (Mat traceless)

variable {T R w a b t M : ℝ} {A B : ℝ → Mat} {X Y Z : ℝ → Point}
variable {g : ℝ → ℝ} {D : ℝ → Set Mat}

theorem wedge_abs (x y : Point) : |FlowJacobian.wedge x y| ≤ normE x * normE y := by
  refine abs_le.mpr ⟨?_,OldFlow.wedge_bound _ _⟩
  have ht := OldFlow.wedge_bound y x
  rw [show FlowJacobian.wedge y x = -FlowJacobian.wedge x y by simp [FlowJacobian.wedge], mul_comm] at ht
  linarith

theorem wedge_variation (hab : a ≤ b) (hX : LinearPath B a b X) (hY : LinearPath A a b Y)
    (hA : ∀ᵐ r, r ∈ Icc a b → traceless (A r))
    (hm : ∀ r ∈ Icc a b, normE ((B r - A r) (X r))*normE (Y r) ≤ M) :
    |FlowJacobian.wedge (X b) (Y b) - FlowJacobian.wedge (X a) (Y a)| ≤ (b-a)*M := by
  let F := fun r => FlowJacobian.wedge (X r) (Y r)
  have hc : AbsolutelyContinuousOnInterval F a b :=
    ((OldFlow.ac_fst hX.ac).fun_mul (OldFlow.ac_snd hY.ac)).sub
      ((OldFlow.ac_fst hY.ac).fun_mul (OldFlow.ac_snd hX.ac))
  change |F b - F a| ≤ _
  rw [← hc.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrableOn_const (C := M)
    (μ := volume) (s := Icc a b) measure_Icc_lt_top.ne) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hA,
      ae_restrict_of_ae hX.law,ae_restrict_of_ae hY.law] with r hr ha hx hy
    have hD : HasDerivAt F (FlowJacobian.wedge ((B r - A r) (X r)) (Y r)) r := by
      refine (FlowJacobian.wedge_derivative (hx hr) (hy hr)).congr_deriv ?_
      have hs := FrameExistence.wedge_trace (ha hr) (X r) (Y r)
      simp only [FlowJacobian.wedge, sub_apply, Prod.fst_sub, Prod.snd_sub] at hs ⊢
      linarith
    rw [Real.norm_eq_abs,hD.deriv]
    exact (wedge_abs _ _).trans (hm r hr)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]

theorem ordinate_variation (h : CommonGrowth D g 0 T R) (ht : t ∈ Icc 0 T)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1) (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hA : Selected D 0 T A) (hB : Selected D 0 T B)
    (hiA : IntervalIntegrable A volume 0 t) (hiB : IntervalIntegrable B volume 0 t)
    (htA : ∀ᵐ r, r ∈ Icc 0 t → traceless (A r))
    (htB : ∀ᵐ r, r ∈ Icc 0 t → traceless (B r))
    (hM : 0 ≤ M) (hcmp : ∀ r ∈ Icc 0 t, ∀ v, normE ((B r - A r) v) ≤ M * normE v)
    (hY : LinearPath A 0 t Y) (hZ : LinearPath B 0 t Z) (he : Y t = Z t)
    (hv : PV.radius (Y t) ≤ w / g t) :
    |(Y 0).2 - (Z 0).2| ≤ t * (R^2 * w * M) := by
  obtain ⟨X,hX,h₀⟩ := OldFlow.linear_exists ht.1 hiB (1,0)
  have hmem := polar_inner h ht hg hw hv
  have hb (r : ℝ) (hr : r ∈ Icc 0 t) : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
  have h₁ (r : ℝ) (hr : r ∈ Icc 0 t) : normE (X r) ≤ R*g r := by
    have hu := h B hB le_rfl hr.1 (hb _ hr).2 (hX.restrict (left_mem_Icc.mpr ht.1) hr)
    rw [hg₀,mul_one,h₀,show normE (1,0) = 1 by simp [normE,Stretch.length],mul_one] at hu
    exact hu
  have h₂ (r : ℝ) (hr : r ∈ Icc 0 t) : normE (Y r) ≤ R*(w/g r) := by
    have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left hr.1
    have hi : IntervalIntegrable A volume r t := hiA.mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc hr) right_mem_uIcc)
    have hm := polar_transport h (hb r hr) ⟨hr.2,ht.2⟩ hg hA hi
      (htA.mono fun _ h' h'' => h' (hsub h''))
      (hY.restrict hr (right_mem_Icc.mpr ht.1)) hmem
    exact polar_outer ⟨A,hA⟩ (hb r hr) (hg r (hb r hr)) hw hR hm
  have h₃ (r : ℝ) (hr : r ∈ Icc 0 t) :
      normE ((B r - A r) (X r)) * normE (Y r) ≤ R^2 * w * M := by
    have hp := hg _ (hb r hr)
    refine (mul_le_mul ((hcmp _ hr _).trans (mul_le_mul_of_nonneg_left (h₁ r hr) hM))
      (h₂ r hr) (normE_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h₄ := wedge_variation ht.1 hX hY htA h₃
  rw [he,hX.wedge_eq hZ htB (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1),h₀,
    abs_sub_comm,sub_zero] at h₄
  simpa [FlowJacobian.wedge] using h₄

end GsqgSingular.BareTangent
