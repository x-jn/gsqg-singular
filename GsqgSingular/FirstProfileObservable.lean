/- Jianuo Xu, 2026. CC BY 4.0.
   The observable argument adapts Conservation.lean to the C¹ strip. -/
module

public import GsqgSingular.FirstProfileState
public import GsqgSingular.Hamiltonian
public import GsqgSingular.Endpoint

@[expose] public section

/-!
# Scalar conservation on a single first strip

The additional stream need only be smooth at each time. Its spatial
support is separated from the source, which itself is allowed to be
merely integrable. This does not assert conservation of a single
strip's Hamiltonian in the presence of the younger velocity.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory EnergyUnique Synthesis Scales
open scoped ContDiff

variable {α δ b t f γ M : ℝ} {d : FrameChain.WaveBounds} {K : ℕ → ℝ}
  {a g : Path} {q h ψ : Field} {F : ℝ → ℝ}

theorem integrated_transport (hu : α ≤ 2) (hq : SmoothPeriodic q)
    (hh : SmoothPeriodic h) (hψ : SmoothPeriodic ψ) :
    (∫ x in cell, fderiv ℝ q x (velocity α h x + rotatedGradient ψ x)) = 0 := by
  have h₀ {β : ℝ} (hb : β ≤ 2) {r : Field} (hr : SmoothPeriodic r) :
      IntegrableOn (fun x => fderiv ℝ q x (velocity β r x)) cell ∧
      (∫ x in cell, fderiv ℝ q x (velocity β r x)) = 0 := by
    have hv : ContDiff ℝ 1 (velocity β r) := (velocity_smooth hb hr).of_le (by simp)
    have hp := velocity_periodic β r
    exact ⟨((hq.1.continuous_fderiv (by simp)).clm_apply hv.continuous).continuousOn
        |>.integrableOn_compact Gradient.cell_compact,
      Hamiltonian.integral_transport hq hv hp
        (FourierDeriv.divergence_free hv hp (velocity_law hb hr))⟩
  obtain ⟨h₁,h₁'⟩ := h₀ hu hh
  obtain ⟨h₂,h₂'⟩ := h₀ le_rfl hψ
  rw [← inactive_velocity hψ]
  simp_rw [map_add]
  rw [integral_add h₁ h₂,h₁',h₂',add_zero]

theorem State.observable (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hc : OnCell (T b) δ a) (H : State α b δ f γ M d K a g)
    (hF : ContDiff ℝ ∞ F) (ht : t ∈ Icc 0 (T b)) :
    mean (F ∘ g t) = mean (F ∘ g 0) := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [he]
  let S := T b
  let Q : Path := fun r => F ∘ g r
  have hS := T_pos b
  have hQ : COne S Q :=
    (hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn H.joint
  let E := fun r => ∫ x in cell, Q r x
  have hprod : Icc 0 S ×ˢ cell ⊆ Icc 0 S ×ˢ (univ : Set Point) :=
    Set.prod_mono Subset.rfl (subset_univ _)
  have hc' := hQ.continuousOn.mono hprod
  have he : ContinuousOn E (Icc 0 S) := continuous_integral (F := Q) hc'
  have hd' (r) (hr : r ∈ Ioo 0 S) : HasDerivAt E 0 r := by
    have hr' := Ioo_subset_Icc_self hr
    have hj : SmoothPeriodic (Q r) := ⟨hF.comp (H.regular r hr').1,
      fun x k => congrArg F ((H.regular r hr').2 x k)⟩
    have hψ : SmoothPeriodic (PeriodicYoung.stream α δ (a r)) :=
      ⟨PeriodicYoung.stream_smooth ha hu hδ hd (hc.integrable r hr'),
        PeriodicYoung.stream_periodic ha hu δ _⟩
    have hz := integrated_transport hu.le hj
      (GlobalEnergy.smul_reg (H.regular r hr') (δ^α)) hψ
    apply (deriv_integral (F := Q) (D := UniformDecay.time S Q)
      hc' ((hQ.time_cont hS).mono hprod)
      (fun _ hs x _ => (hQ.time_deriv (Ioo_subset_Icc_self hs) x).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)) hr).congr_deriv
    rw [← neg_zero,← hz,← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have hd₁ := (H.rough r hr' x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hd₂ := (hF.differentiable (by simp) (g r x)).hasFDerivAt.comp_hasDerivAt r hd₁
    have hd₃ := (hQ.time_deriv hr' x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    change UniformDecay.time S Q r x = -(fderiv ℝ (F ∘ g r) x _)
    rw [fderiv_comp x (hF.differentiable (by simp) _)
      ((H.regular r hr').1.differentiable (by simp) x)]
    simpa only [ContinuousLinearMap.comp_apply,map_neg] using hd₃.unique hd₂
  obtain ⟨_,_,heq⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hp
    (he.mono (Icc_subset_Icc_right ht.2)) (fun _ hr => hd' _ ⟨hr.1,hr.2.trans_le ht.2⟩)
  have hEq : E t = E 0 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp heq.symm).resolve_right (sub_ne_zero.mpr hp.ne'))
  exact congrArg (((2*Real.pi)^2)⁻¹ * ·) hEq

theorem State.l2_eq (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hc : OnCell (T b) δ a) (H : State α b δ f γ M d K a g)
    (ht : t ∈ Icc 0 (T b)) :
    mean (fun x => g t x ^ 2) = mean (fun x => g 0 x ^ 2) :=
  H.observable ha hu hδ hd hc (F := fun x => x^2) (contDiff_id.pow 2) ht

end GsqgSingular.FirstProfile
