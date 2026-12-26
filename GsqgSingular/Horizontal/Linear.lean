/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Response
public import GsqgSingular.GraphKernelFrozen

@[expose] public section

/-!
# Uniqueness and the diagonal linear response

The degree-one pushforward is a multiplier on the original frequencies.
The identity holds as an equality in the space of continuous paths for
almost every frequency. All times and all jet orders share the same
exceptional set.
-/

noncomputable section
open MeasureTheory
namespace GsqgSingular.Horizontal

theorem Tests.singleton {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {μ : Measure ℝ} {M : (Fin 1 → ℝ) → X}
    {G : ℝ → X} (h : Tests (Measure.pi (fun _ : Fin 1 => μ)) (fun k => ∑ i, k i) M μ G)
    (hi : Integrable M (Measure.pi (fun _ : Fin 1 => μ))) (hg : Integrable G μ) :
    G =ᵐ[μ] fun k => M (fun _ => k) := by
  have hν := (measurePreserving_funUnique μ (Fin 1)).symm _
  refine h.unique ?_ hg (hν.integrable_comp_of_integrable hi)
  intro φ _ _
  refine (hν.integral_comp' (fun k => φ (∑ i, k i) • M k)).symm.trans ?_
  refine integral_congr_ae (ae_of_all μ fun k => ?_)
  change φ (∑ _ : Fin 1, k) • M (fun _ => k) = φ k • M (fun _ => k)
  simp

namespace KernelData
open VerticalJet Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} {D : KernelData ε m} {W : Weights T}

set_option synthInstance.maxHeartbeats 120000

set_option maxHeartbeats 600000 in
theorem Represents.unique
    {p p' : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}
    (h : D.Represents W μ p) (h' : D.Represents W μ p') : p = p' := by
  funext n
  match n with
  | 0 => exact h.zero.trans h'.zero.symm
  | 1 => exact h.one.trans h'.one.symm
  | n+2 =>
    apply ContinuousMultilinearMap.ext
    intro u
    exact eq_of_coeff_ae ((h.coefficient n u).2.unique (h'.coefficient n u).2
      (finite_coeff _).integrable (finite_coeff _).integrable)

namespace Response

set_option maxHeartbeats 600000 in
theorem unique (R R' : D.Response W μ) : R = R' := by
  have hp := R.nonlinear.unique R'.nonlinear
  have hL : R.L = R'.L := by
    ext u : 1
    exact eq_of_coeff_ae ((R.linear u).2.unique (R'.linear u).2
      (finite_coeff _).integrable (finite_coeff _).integrable)
  cases R
  cases R'
  dsimp only at hp hL
  cases hL
  cases hp
  rfl

variable (R : D.Response W μ)

theorem diagonal (u : Strip W μ ε m) :
    coeff (R.L u) =ᵐ[μ] fun k =>
      D.kernel W (fun _ : Fin 1 => k) (fun _ => coeff u k) :=
  (R.linear u).2.singleton (R.linear u).1 (finite_coeff _).integrable

theorem mode (u : Strip W μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
      coord (domain ε) m 0 (coeff (R.L u) k t) y =
        GraphKernel.mode D.α D.c D.χ D.q (W.ω t) (fun _ : Fin 1 => k)
          (fun _ => value 0 (coeff u k t)) y := by
  filter_upwards [R.diagonal u] with k hk
  intro t y
  rw [hk]
  exact (D.tuple (W.ω_pos t).le (fun _ : Fin 1 => k) (fun _ => coeff u k t)).output_apply y

/-- For the full potential and the prescribed bump, the Fréchet
derivative is the frozen multiplier in (nl:linear). -/
theorem frozen {φ : ℝ → ℝ} (hφ : Band.Bump ε φ) (hc : D.c = GraphKernel.greenConstant D.α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (u : Strip W μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
      coord (domain ε) m 0 (coeff (R.L u) k t) y =
        GraphKernel.linearSymbol D.α φ (W.ω t) (atTime u t) y k := by
  filter_upwards [R.mode u] with k hk
  intro t y
  rw [hk t y, hc, hχ, hq]
  exact (GraphKernel.linear_multiplier D.ha D.hb hφ D.upper y.property
    (W.ω t) (fun _ : Fin 1 => k) (fun _ => value 0 (coeff u k t))
    (GraphKernel.value_measurable _ _) (fun _ => value_le _ _ _)).2

end Response
end KernelData
end GsqgSingular.Horizontal
