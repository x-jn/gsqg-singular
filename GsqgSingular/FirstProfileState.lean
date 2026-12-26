/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfilePhysical
public import GsqgSingular.FirstProfileGraph
public import GsqgSingular.FirstProfileScales

@[expose] public section

/-!
# First-strip inputs and physical output

The inputs are stated in graph coordinates and involve no conclusion
about physical transport, smoothness, or matrix estimates. The output
uses the actual periodic scalar and its Fourier velocity.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel FirstStretch FrameChain
open GraphKernel (firstWave)
open scoped Real ContDiff

/-- The nonlinear estimates used after choosing a first graph. The
jet bounds at the initial time may depend on L. -/
structure GraphData (α L P δ f e D E : ℝ) (N : ℕ) (H : ℕ → ℝ)
    (φ : ℝ → ℝ) (u : ℝ → ℂ) (a : Path) (Z : Event → ℝ) : Prop where
  admissible : Admissible e (Icc (-(time L)) 0) (signedDensity φ) Z
  period : ∀ s ∈ Icc (-(time L)) 0, ∀ y ∈ bands e,
    Function.Periodic (fun x => Z ((s,x),y)) (2*π*N)
  odd : ∀ s ∈ Icc (-(time L)) 0, ∀ x, ∀ y ∈ bands e, Z ((s,-x),-y) = -Z ((s,x),y)
  equation : ∀ t ∈ full L, Equation α (time L) P δ e f (signedDensity φ) Z a t
  fifth : Fifth e (time L) f E Z
  start : AtStart e (time L) f H Z
  size : ∀ s ∈ Icc (-(time L)) 0, ∀ x, ∀ y ∈ bands e,
    |Z ((s,x),y)| ≤ D * FirstStretch.freq L
  vertical : ∀ s ∈ Icc (-(time L)) 0, ∀ x, ∀ y ∈ bands e,
    ‖fderivWithin ℝ Z (shape (Icc (-(time L)) 0) (bands e))
      ((s,x),y) ((0,0),1)‖ ≤ D * FirstStretch.freq L
  temporal : ∀ s ∈ Icc (-(time L)) 0, ∀ x, ∀ y ∈ bands e,
    ‖fderivWithin ℝ Z (shape (Icc (-(time L)) 0) (bands e))
      ((s,x),y) ((1,0),0)‖ ≤ D * FirstStretch.freq L
  approximation : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands e,
    |Z ((t-time L,x),y) - waveAt L f t * firstWave u (x,y)| ≤ D * noise L

/-- Conclusions for the genuine strip with amplitude one. The matrix
and the self velocity both use the physical amplitude δ^α. -/
structure State (α b δ f γ M : ℝ) (d : WaveBounds) (K : ℕ → ℝ) (a g : Path) : Prop where
  joint : COne (Scales.T b) g
  regular : ∀ t ∈ Icc 0 (Scales.T b), SmoothPeriodic (g t)
  even : ∀ t ∈ Icc 0 (Scales.T b), Function.Even (g t)
  range : ∀ t ∈ Icc 0 (Scales.T b), ∀ x, g t x ∈ Icc 0 1
  plateau : ∀ t ∈ Icc 0 (Scales.T b), ∀ x : Point, |x.2| ≤ 17/20*δ → g t x = 1
  outside : ∀ t ∈ Icc 0 (Scales.T b), ∀ x : Point,
    23/20*δ ≤ |x.2| → |x.2| ≤ π → g t x = 0
  rough : ∀ t ∈ Icc 0 (Scales.T b),
    Advected α (Scales.T b) δ g t (Synthesis.rotatedGradient (PeriodicYoung.stream α δ (a t)))
  true_velocity : ∀ t ∈ Icc 0 (Scales.T b), ∀ r : Field,
    SmoothPeriodic r → a t =ᵐ[volume.restrict cell] r →
    Advected α (Scales.T b) δ g t (Synthesis.velocity α r)
  fifth : ∀ t ∈ Icc 0 (Scales.T b), ∀ k ≤ 5, ∀ x, δ^k * ‖iteratedFDeriv ℝ k (g t) x‖ ≤ M
  start : ∀ k : ℕ, ∀ x, δ^k * ‖iteratedFDeriv ℝ k (g 0) x‖ ≤ K k
  drift : Budget δ (Scales.T b) γ (flow α δ g)
  first : ∀ τ, (wave f (matrix α δ g)).first d b τ

variable {α b δ f γ M : ℝ} {K : ℕ → ℝ} {d : WaveBounds} {a g : Path}

theorem State.first_derivative (H : State α b δ f γ M d K a g)
    {t : ℝ} (ht : t ∈ Icc 0 (Scales.T b)) (x : Point) :
    δ * ‖fderiv ℝ (g t) x‖ ≤ M := by
  simpa only [pow_one,norm_iteratedFDeriv_one] using H.fifth t ht 1 (by decide) x

end GsqgSingular.FirstProfile
