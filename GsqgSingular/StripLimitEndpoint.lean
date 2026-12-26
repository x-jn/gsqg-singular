/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitJoint
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

/-!
# The first-order equations on the left face of the terminal time

The scalar trace defines the value at T, independently of the arbitrary
off-lifespan values of the maximal solution. The velocity Fourier law
and one-sided transport equation hold at this face.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.StripLimit

variable {α T M : ℝ} {f z : Field} {ψ : Path} {v : Velocity}
variable {J : Set ℝ} {A : ℝ → ℝ}

/-- Fill in the scalar trace. Only the restriction to times at most T
is relevant. -/
def closeScalar (T : ℝ) (ψ : Path) (z : Field) : Path :=
  fun t => if t < T then ψ t else z

theorem regular_near_end (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v) :
    ∀ᶠ t in 𝓝[<] T, SmoothPeriodic (ψ t) ∧ ContDiff ℝ ∞ (v t) ∧ Periodic (v t) ∧
      VelocityLaw α (ψ t) (v t) := by
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  obtain ⟨b, htb, hbt⟩ := exists_between ht.2
  have h := hs b (ht.1.trans_lt htb) hbt
  have ht' : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  exact ⟨Lifetime.slice h ht', h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht', trivial⟩),
    h.velocityPeriodic _ ht', h.law _ ht'⟩

theorem VelocityTrace.face_continuous (hv : VelocityTrace T v J M A) (hT : 0 < T) :
    Continuous (v T) :=
  hv.1.comp_continuous (f := fun x => (T,x)) (continuous_const.prodMk continuous_id)
    (fun _ => ⟨right_mem_Icc.mpr hT.le, trivial⟩)

theorem terminal_law (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (hv : VelocityTrace T v J M A) (hz : Continuous z)
    (h₀ : TendstoUniformly ψ z (𝓝[<] T)) : VelocityLaw α z (v T) := by
  have hr := regular_near_end hT hs
  have hc := hv.face_continuous hT
  have hlim := hv.2.2.2.2.2.2.1
  have h₁ : TendstoUniformly (fun t x => (v t x).1) (fun x => (v T x).1) (𝓝[<] T) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε] with t ht
    exact fun x => (le_max_left _ (dist (v T x).2 (v t x).2)).trans_lt (ht x)
  have h₂ : TendstoUniformly (fun t x => (v t x).2) (fun x => (v T x).2) (𝓝[<] T) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε] with t ht
    exact fun x => (le_max_right (dist (v T x).1 (v t x).1) _).trans_lt (ht x)
  intro k
  have h := SmoothTrace.fourier_uniform h₀ hz (hr.mono fun _ h => h.1.1.continuous) k
  constructor
  · refine tendsto_nhds_unique (SmoothTrace.fourier_uniform h₁ hc.fst
      (hr.mono fun _ h => h.2.1.continuous.fst) k) ((h.const_mul _).congr' ?_)
    exact hr.mono fun _ h => (h.2.2.2 k).1.symm
  · refine tendsto_nhds_unique (SmoothTrace.fourier_uniform h₂ hc.snd
      (hr.mono fun _ h => h.2.1.continuous.snd) k) ((h.const_mul _).congr' ?_)
    exact hr.mono fun _ h => (h.2.2.2 k).2.symm

theorem terminal_transport (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (hv : VelocityTrace T v J M A)
    (h₀ : TendstoUniformly ψ z (𝓝[<] T))
    (hD : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T))
    (x : Point) :
    HasDerivWithinAt (fun t => closeScalar T ψ z t x)
      (-(fderiv ℝ z x (v T x))) (Iic T) T := by
  let p : ℝ → ℝ := fun t => closeScalar T ψ z t x
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt p (-(fderiv ℝ (ψ t) x (v t x))) t := by
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    have h := hs b (ht.1.trans htb) hbt
    have h' := (h.transport t ⟨ht.1.le, htb.le⟩ x).hasDerivAt (Icc_mem_nhds ht.1 htb)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht.2] with s hst
    exact congrFun (ite_eq_left (show s < T from hst) : closeScalar T ψ z s = ψ s) x
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 T) (f := p)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ (Ioo_mem_nhdsLT hT) ?_
  · have ht : Tendsto p (𝓝[<] T) (𝓝 (z x)) := by
      refine (h₀.tendsto_at x).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hst
      exact congrFun (ite_eq_left (show s < T from hst) : closeScalar T ψ z s = ψ s).symm x
    have he : p T = z x := by simp [p, closeScalar]
    rw [ContinuousWithinAt, he]
    exact ht.mono_left (nhdsWithin_mono T Ioo_subset_Iio_self)
  · have he : Continuous (fun p : (Point →L[ℝ] ℝ) × Point => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hlim := (hD.tendsto_at x).prodMk_nhds (hv.2.2.2.2.2.2.1.tendsto_at x)
    refine (he.continuousAt.tendsto.comp hlim).neg.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact (hd t ht).deriv.symm

end GsqgSingular.StripLimit
