/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedPairing
public import GsqgSingular.GlobalEnergyConvolution

@[expose] public section

/-!
# The closed-slab Sobolev statement and the spectral identity

The integral identities specify the weak derivative directly on
periodic lifts. No value assigned to a derivative at the origin
is used in the passage to the terminal time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open StrictPeak StripLimit Terminal
open MovingFrame (Mat)

variable {α b P p M t : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem curl_fourier (ha : 1 < α) (hb : 0 < b)
    (o : Outcome α P f χ v z M A B) (h : Curvature P v) (he : Envelope b P v)
    (ht : t ∈ Icc 0 P) : fourier (rotation (v t)) = spectral α (closeScalar P χ z t) := by
  have hp := o.blowup.2.1
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    rw [closeScalar,ite_eq_right (lt_irrefl P)]
    funext k
    let F := fun q : Point × Point × Mat => (Shear.curl q.2.2 : ℂ) * Shift.phase k q.1
    have hc : Continuous F := (Complex.continuous_ofReal.comp
      (Shear.continuous_curl.comp continuous_snd.snd)).mul ((Shift.continuous_phase k).comp continuous_fst)
    have hh (x : Point) (_ : x ∈ cell) (y : Point) (H : Mat) :
        ‖F (x,y,H)‖ ≤ 2 * (‖y‖ + ‖H‖) := by
      unfold F
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,GlobalEnergy.Tail.phase_norm,mul_one]
      exact (Shear.curl_le H).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) zero_le_two)
    have hj := (paired hb o h he F hc zero_le_two hh).2
    have hlim : Tendsto (fun t => fourier (rotation (v t)) k) (𝓝[<] P)
        (𝓝 (fourier (rotation (v P)) k)) :=
      (tendsto_const_nhds (x := ((2 * π)^2)⁻¹)).smul
        ((hj P (right_mem_Icc.mpr hp.le)).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hp) Ico_subset_Icc_self)))
    have hr := regular_near_end hp (fun s h₁ h₂ => solved o (t := s) ⟨h₁,h₂⟩)
    have hz := SmoothTrace.fourier_uniform o.trace o.regular.continuous
      (hr.mono fun _ hs => hs.1.1.continuous) k
    refine tendsto_nhds_unique hlim ((hz.const_mul ((freq k ^ α : ℝ) : ℂ)).congr' ?_)
    filter_upwards [hr] with s hs
    exact (congrFun (rotation_fourier ha hs.2.1 hs.2.2.1 hs.2.2.2) k).symm
  obtain ⟨s,hs,hs'⟩ := exists_between h'
  have hsol := solved o ⟨ht.1.trans_lt hs,hs'⟩
  have ht' : t ∈ Icc 0 s := ⟨ht.1,hs.le⟩
  have hv : ContDiff ℝ ∞ (v t) := hsol.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht',trivial⟩)
  rw [closeScalar,ite_eq_left h']
  exact rotation_fourier ha hv (hsol.velocityPeriodic t ht') (hsol.law t ht')

theorem velocity_continuity (o : Outcome α P f χ v z M A B) (hp : 0 < p)
    (ht : t ∈ Icc 0 P) :
    IntegrableOn (fun x => ‖v t x‖ ^ p) cell ∧
    (∀ s ∈ Icc 0 P, IntegrableOn (fun x => ‖v s x - v t x‖ ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, ‖v s x - v t x‖ ^ p) (𝓝[Icc 0 P] t) (𝓝 0) := by
  have hc := velocity_continuous o ht
  let F := fun s x => ‖v s x - v t x‖ ^ p
  have hF (s) (hs : s ∈ Icc 0 P) : Continuous (F s) :=
    ((velocity_continuous o hs).sub hc).norm.rpow_const fun _ => Or.inr hp.le
  refine ⟨(hc.norm.rpow_const (p := p) (fun _ => Or.inr hp.le)).continuousOn.integrableOn_compact
    isCompact_Icc,fun s hs => (hF s hs).continuousOn.integrableOn_compact isCompact_Icc,?_⟩
  have ht' : ∀ᶠ s in 𝓝[Icc 0 P] t, s ∈ Icc 0 P := self_mem_nhdsWithin
  have hM := o.velocity.2.2.2.2.1
  have hb (s) (hs : s ∈ Icc 0 P) : ∀ᵐ x ∂volume.restrict cell, ‖F s x‖ ≤ (M+M)^p :=
    Eventually.of_forall fun x => by
      unfold F
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hM s hs x) (hM t ht x))) hp.le
  have hl (x : Point) : Tendsto (fun s => F s x) (𝓝[Icc 0 P] t) (𝓝 0) := by
    have hy := (velocity_temporal o x t ht).tendsto
    simpa only [F,sub_self,norm_zero,Real.zero_rpow hp.ne'] using
      ((hy.sub (tendsto_const_nhds (x := v t x))).norm.rpow_const (Or.inr hp.le))
  simpa only [F,integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => 0) (fun _ => (M+M)^p)
    (ht'.mono fun s hs => (hF s hs).aestronglyMeasurable) (ht'.mono hb)
    (integrableOn_const (show volume cell ≠ ⊤ from isCompact_Icc.measure_ne_top))
    (Eventually.of_forall hl)


theorem curl_continuity (hb : 0 < b) (o : Outcome α P f χ v z M A B)
    (h : Curvature P v) (he : Envelope b P v) (hp : 0 < p) (ht : t ∈ Icc 0 P) :
    (∀ s ∈ Icc 0 P, IntegrableOn (fun x => |rotation (v s) x - rotation (v t) x| ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, |rotation (v s) x - rotation (v t) x| ^ p)
      (𝓝[Icc 0 P] t) (𝓝 0) := by
  obtain ⟨hi,hl⟩ := gradient_continuity hb o h he hp ht
  let F := fun s x => |rotation (v s) x - rotation (v t) x| ^ p
  let G := fun s x => ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p
  have hm (s) : Measurable (rotation (v s)) :=
    Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ _)
  have hw (s x) : F s x ≤ 2^p * G s x := by
    unfold F G
    rw [← Real.mul_rpow zero_le_two (norm_nonneg _)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    have h' := Shear.curl_le (fderiv ℝ (v s) x - fderiv ℝ (v t) x)
    rw [Shear.curl_sub] at h'
    exact h'
  have hF (s) (hs : s ∈ Icc 0 P) : IntegrableOn (F s) cell := by
    apply (hi s hs |>.const_mul (2^p)).mono'
      ((((hm s).sub (hm t)).norm.pow_const p).aestronglyMeasurable)
    exact Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).le.trans (hw s x)
  refine ⟨hF,?_⟩
  have hu : Tendsto (fun s => 2^p * ∫ x in cell, G s x) (𝓝[Icc 0 P] t) (𝓝 0) := by
    simpa only [G,mul_zero] using hl.const_mul (2^p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun s => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hF s hs) ((hi s hs).const_mul _) measurableSet_Icc fun x _ => hw s x

/-- An integral formulation of closed-slab velocity continuity in
W¹ᵖ and minus curl continuity in Lᵖ. -/
def Sobolev (α P p : ℝ) (χ : Path) (v : Velocity) (z : Field) : Prop :=
  ∀ t ∈ Icc 0 P,
    (∀ φ : Field, SmoothPeriodic φ → ∀ L : Point →L[ℝ] ℝ, ∀ e : Point,
      let F := fun x => φ x * L (fderiv ℝ (v t) x e) + L (v t x) * fderiv ℝ φ x e
      IntegrableOn F cell ∧ (∫ x in cell, F x) = 0) ∧
    fourier (rotation (v t)) = spectral α (closeScalar P χ z t) ∧
    IntegrableOn (fun x => ‖v t x‖ ^ p) cell ∧
    IntegrableOn (fun x => ‖fderiv ℝ (v t) x‖ ^ p) cell ∧
    IntegrableOn (fun x => |rotation (v t) x| ^ p) cell ∧
    (∀ s ∈ Icc 0 P, IntegrableOn (fun x => ‖v s x - v t x‖ ^ p) cell ∧
      IntegrableOn (fun x => ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p) cell ∧
      IntegrableOn (fun x => |rotation (v s) x - rotation (v t) x| ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, ‖v s x - v t x‖ ^ p) (𝓝[Icc 0 P] t) (𝓝 0) ∧
    Tendsto (fun s => ∫ x in cell, ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p)
      (𝓝[Icc 0 P] t) (𝓝 0) ∧
    Tendsto (fun s => ∫ x in cell, |rotation (v s) x - rotation (v t) x| ^ p)
      (𝓝[Icc 0 P] t) (𝓝 0)

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap

variable {α b P p M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.sobolev (h : History α b P f χ v z M A B) (ha : 1 < α) (hb : 0 < b)
    (hp : 0 < p) : Sobolev α P p χ v z := by
  intro t ht
  have he := h.2.2.2.2.2.2.1
  have hc := h.2.2.2.2.2.2.2.1
  obtain ⟨hi,hv,hv'⟩ := velocity_continuity h.1 hp ht
  obtain ⟨_,hj⟩ := h.uniform_moments hb hp
  obtain ⟨hd,hd'⟩ := h.gradient_continuity hb hp ht
  obtain ⟨hz,hz'⟩ := curl_continuity hb h.1 hc he hp ht
  exact ⟨fun _ hφ => weak hb h.1 hc he ht hφ,curl_fourier ha hb h.1 hc he ht,hi,
    (hj _ ht).1,(h.rotation_moment hb hp ht).1,
    fun s hs => ⟨hv s hs,hd s hs,hz s hs⟩,hv',hd',hz'⟩

end GsqgSingular.Causal.Observed.Diagonal
