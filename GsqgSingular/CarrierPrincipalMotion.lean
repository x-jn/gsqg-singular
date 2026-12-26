/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalClock
public import GsqgSingular.LateGraphMotion
public import GsqgSingular.PropagatorWaveJets

@[expose] public section

/-!
# From the normalized jet trajectory to the moving clock

The comparison is with the unmodified exponential r on the late time
interval. The early amplitude is frozen only in the norm.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph Propagator
open StripProfile (WaveJetBounds)
open Hyperplane (scaleMu scaleQ)
open FirstScale (duration)
open scoped ComplexConjugate ENNReal

variable {α ε R L E M : ℝ} {m i : ℕ} {φ : ℝ → ℝ}
    (A : Motion L E) (b c : ℕ)

theorem amplitude_eq (α : ℝ) :
    (A.clock α b c).r = Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹) := by
  funext t
  change 1/L^78 * Real.exp (FirstScale.growth A.f L * t) = _
  rw [one_div, Hyperplane.growth_eq]
  rfl

theorem terminal (α : ℝ) : (A.clock α b c).r₀ = L^(-78:ℝ) := by
  change 1 / L^78 = _
  rw [one_div, Real.rpow_neg A.positive.le,
    show (78:ℝ) = ((78:ℕ):ℝ) by norm_num, Real.rpow_natCast]


variable (w : StripProfile α ε φ) {Y : ℝ → Jet (domain ε) m}
    {u : Jet (domain ε) m}

theorem in_time (hY : Propagator.Solves (w.jetField A.schedule m 1) 0 A.s 0 A.s (Y A.s) Y)
    (h : WaveJetBounds A.s (-2 * duration A.c₀ A.f L) (-duration A.c₀ A.f L) (scaleQ L) i
      (Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹)) u Y) :
    InTime (A.clock α b c) i u (WeightedStep.curve hY.continuousOn) := by
  constructor
  · intro t ht
    rw [Moving.re, amplitude_eq]
    exact h.early t ht
  intro t ht
  rw [reference_apply, amplitude_eq]
  exact h.late t ht

theorem moving_rate (hY : Propagator.Solves (w.jetField A.schedule m 1) 0 A.s 0 A.s (Y A.s) Y) :
    let U := WeightedStep.curve hY.continuousOn
    (A.clock α b c).TimeDeriv U (rate w A.scalePath A.shearPath U) :=
  curve_rate (A.clock α b c) w A.schedule A.scalePath A.shearPath
    (fun _ => rfl) (fun _ => rfl) hY

theorem early_payment (α : ℝ) (hp : scaleQ L ^ i ≤ Real.exp (A.c₀ * L)) :
    (A.clock α b c).Q ^ i ≤ Real.exp ((A.clock α b c).h * (A.clock α b c).S) := by
  rw [A.growth_duration]
  exact hp


theorem moving_pair (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {G : Grid} {K K' : ℝ≥0∞} {U : C(Icc A.s (0:ℝ), Jet (domain ε) m)}
    (h : InTime (A.clock α b c) i u U)
    (hf : A.f ≤ R) (hu : ‖u‖ ≤ M) (hp : scaleQ L ^ i ≤ Real.exp (A.c₀ * L))
    {V : Weights (Icc A.s (0:ℝ))} {u' v' : Space G K' V (domain ε) m}
    (hw : ∀ t, V.w t = 1) (hω : ∀ t, V.ω t = 1) (hρ : ∀ t, V.ρ t ≤ A.f)
    (he : ∀ j, coeff u' j = coeff (ell G K (A.clock α b c).W h₀ hε U) j)
    (hv : ∀ j, coeff v' j = coeff (primitive G K (A.clock α b c).W h₀ hε U) j) :
    let C := 4 * Real.exp R * 2^m * (1+M)
    ‖u'‖ + ‖v'‖ ≤ C * L^(-78:ℝ) ∧ C * L^(-78:ℝ) ≤ C * L^(-20:ℝ) := by
  intro C
  have hM := (norm_nonneg _).trans hu
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨?_,mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le A.large (by norm_num)) hc⟩
  unfold C
  rw [← terminal A b c α, mul_assoc _ (1+M)]
  exact plain_pair h₀ hε G K (A.clock α b c).W U (M := (1+M) * (A.clock α b c).r₀) hw hω (fun t => (hρ t).trans hf)
    (mul_nonneg (by positivity) (A.clock α b c).rpos.le)
    (h.uniform (Hyperplane.scaleQ_ge_one L) hu (early_payment A b c α hp)) he hv


theorem moving_mass (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ)
    {U : C(Icc A.s (0:ℝ), Jet (domain ε) m)}
    (h : InTime (A.clock α b c) i u U)
    (hf : A.f ≤ R) (hu : ‖u‖ ≤ M) (hc : 2 * Real.exp R * 2^m ≤ scaleQ L) :
    let P := A.clock α b c
    let F := ell G (ENNReal.ofReal K) P.W h₀ hε U
    let E₁ := ell G (ENNReal.ofReal K) P.W h₀ hε (reference P u)
    P.sliceMass P.I F ≤ P.Q^(i+1) ∧
      P.sliceMass P.J F ≤ 2 * Real.exp R * 2^m * (1+M) ∧
      P.sliceMass P.J (F - E₁) ≤ 2 * Real.exp R * 2^m * P.Q^(-(1/4):ℝ) :=
  ⟨h.early_mass h₀ hε G K hf hc,
    h.late_mass h₀ hε G K hf (Hyperplane.scaleQ_ge_one L) hu,
    h.late_error h₀ hε G K hf⟩

end GsqgSingular.Carrier.Principal
