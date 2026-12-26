/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungTrial
public import GsqgSingular.PeriodicYoungSymmetry
public import GsqgSingular.PeriodicYoungInversion
public import GsqgSingular.PeriodicYoungPhysical
public import GsqgSingular.GraphKernelFourier

@[expose] public section

/-!
# Periodic exterior potential on the first strip

Apply `first_young` or `first_rounded` to a finite trial. The following
lemmas use its output and give the exact scaled period convolution, its
Fourier coefficients, inversion, and the spatially smooth cutoff stream.
The physical velocity identity under nesting is `nested_velocity`.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
namespace GsqgSingular.PeriodicYoung

variable {X : Type*} [TopologicalSpace X] {α δ T R l L t : ℝ}
    {N m : ℕ} {f : X → Path}

theorem phase_eq (hn : 0 < N) (he : δ * N = l) (j : ℤ) (x : ℝ) :
    Riesz.wave (-(δ*j)) x = GraphKernel.phase (l * (j / (N:ℝ)) * x) := by
  have hh : l * (j / (N:ℝ)) = δ * j := by
    rw [← he,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [hh,Riesz.wave,GraphKernel.phase]
  congr 1
  push_cast
  ring

theorem Controlled.holomorphic (h : Controlled α δ T l R m N f)
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (z : X) (ht : t ∈ Icc 0 T) (n : ℤ) :
    DifferentiableOn ℂ (modes α δ (f z) t n) domain ∧
    (∀ Y, modes α δ (f z) t (-n) (-Y) = modes α δ (f z) t n Y) ∧
    ∀ Y ∈ domain, modes α δ (f z) t (-n) (conj Y) = conj (modes α δ (f z) t n Y) := by
  refine ⟨mode_holomorphic ha hu hδ hd (h.1.1 z t ht).integrableOn n,?_,
    fun _ hy => mode_conj hδ hd hy _ _ _⟩
  exact mode_neg _ _ (ae_of_all _ fun q => ((h.2.2 z).1 t ht q).1) n

theorem Controlled.support (h : Controlled α δ T l R m N f)
    (z : X) (ht : t ∈ Icc 0 T) (q : Point) : f z t q ≠ 0 → |q.2| ≤ δ/8 :=
  ((h.2.2 z).1 t ht q).2.1

theorem Controlled.fourier (h : Controlled α δ T l R m N f)
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1) (hL : δ*L = 2*π)
    (z : X) (ht : t ∈ Icc 0 T) {y : ℝ} (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (n : ℤ) :
    IntegrableOn (scaledTrace α δ (f z t) n y) (Riesz.segment L) ∧
    modes α δ (f z) t n y =
      L⁻¹ • ∫ x in Riesz.segment L, scaledTrace α δ (f z t) n y x :=
  coefficient ha hu hδ hd hL (h.1.1 z t ht).integrableOn hy hy' n
    (ae_of_all _ (h.support z ht))

theorem Controlled.inverse (h : Controlled α δ T l R m N f)
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hn : 0 < N) (he : δ * N = l) (z : X) (ht : t ∈ Icc 0 T)
    {y : ℝ} (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) (x : ℝ) :
    HasSum (fun j => modes α δ (f z) t j y * GraphKernel.phase (l * (j / (N:ℝ)) * x))
      (potential α δ (f z t) (x,y):ℂ) := by
  simpa only [phase_eq hn he,modes] using inversion ha hu hδ hd
    (h.1.1 z t ht).integrableOn hy hy' (ae_of_all _ (h.support z ht)) x

theorem Controlled.cutoff (h : Controlled α δ T l R m N f)
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1) :
    (∀ z, ∀ t ∈ Icc 0 T, SmoothPeriodic (stream α δ (f z t))) ∧
    ∀ i : ℕ, ∃ B : ℝ, ∀ z, ∀ t ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ i (stream α δ (f z t)) x‖ ≤ B := by
  refine ⟨fun z t ht => ⟨stream_smooth ha hu hδ hd (h.1.1 z t ht).integrableOn,
    stream_periodic ha hu _ _⟩, fun i => ?_⟩
  obtain ⟨A,hA,he⟩ := stream_bound ha hu hδ hd i
  refine ⟨A * (exp (-R) * (volume.restrict cell).real univ),fun z t ht x =>
    (he (h.1.1 z t ht).integrableOn x).trans (mul_le_mul_of_nonneg_left ?_ hA.le)⟩
  have : IsFiniteMeasure (volume.restrict cell) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hb : ∀ᵐ q ∂volume.restrict cell, ‖‖f z t q‖‖ ≤ exp (-R) := by
    filter_upwards with q
    simpa [Real.norm_eq_abs] using ((h.2.2 z).1 t ht q).2.2
  simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] using
    norm_integral_le_of_norm_le_const hb

theorem Controlled.rotation (h : Controlled α δ T l R m N f)
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (z : X) (ht : t ∈ Icc 0 T) {x : Point} (hx : 3/4 < |x.2|) (hx' : |x.2| < 5/4) :
    DifferentiableAt ℝ (potential α δ (f z t)) x ∧
    GraphLevel.hamiltonian (fderiv ℝ (stream α δ (f z t)) (δ • x)) =
      δ • GraphLevel.hamiltonian (fderiv ℝ (potential α δ (f z t)) x) :=
  ⟨potential_differentiable ha hu hδ hd (h.1.1 z t ht).integrableOn
      (fun q _ => h.support z ht q) hx hx',
    stream_velocity ha hu hδ hd (fun q _ => h.support z ht q) hx.le hx'.le⟩

end GsqgSingular.PeriodicYoung
