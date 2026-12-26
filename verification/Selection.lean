/- Jianuo Xu. CC BY 4.0. Independent checks for the single-stage reduction. -/
module

public import GsqgSingular.TrialChoiceAt
public import GsqgSingular.TrialChoiceFramed
public import GsqgSingular.TrialChoiceSegments
public import GsqgSingular.TrialChoiceWaves
public import GsqgSingular.WeightedStepExamples
public import GsqgSingular.OrbitWitness

public section

open Set Filter MeasureTheory GsqgSingular GsqgSingular.TrialChoice
open GsqgSingular.Propagator (StripProfile)
open GsqgSingular.PV.Convolution.Growth (Gevrey)
open GsqgSingular.Scales GsqgSingular.FrameChain
open scoped ContDiff

set_option maxHeartbeats 2900000
set_option maxRecDepth 9000

/-- The Gevrey condition and the inner scale geometry can be imposed together. -/
theorem sample_band :
    ∃ (R e : ℝ) (φ : ℝ → ℝ), StripProfile (3/2) e φ ∧
      Band.Scales (3/2-1) R e ∧ Gevrey univ φ := by
  obtain ⟨R,e,φ,σ,h,hg⟩ := profile (α := 3/2) (by norm_num) (by norm_num)
  exact ⟨R,e,φ,⟨by norm_num,by norm_num,h,σ.pos,σ.thin⟩,σ,hg⟩

/-- The existence claim here still assumes the two profile selections.
Neither hypothesis depends on the final lifespan parameter. -/
theorem trial_reduction {α R e D κ M : ℝ} {φ : ℝ → ℝ}
    {d : WaveBounds}
    (ha : 1 < α) (hu : α < 2) (hd : d.good) (hp : Band.Bump e φ)
    (s : Band.Scales (α-1) R e) (hg : Gevrey univ φ)

    (hκ : 0 < κ) (hD : 0 ≤ D)
    (hseed : ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (H : ℕ → ℝ), f ∈ Icc d.lo d.hi ∧ Seeds ha hu d b c C e D κ M f φ H)
    (hnext : ∀ c C τ : ℝ, 0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → τ ≤ 1 →
      singleStrip ha hu d c C τ e κ M φ) :
    ∀ T : ℝ, 0 < T → WitnessAt α T := by
  obtain ⟨S,hS⟩ := at_band ha hu hd hp s hg hκ hD hseed hnext
  exact fun _ ht => hS.witness_at ha hu ht

#print axioms sample_band
#print axioms TrialChoice.frozen
#print axioms TrialChoice.admissibleTimes.continuous
#print axioms TrialChoice.admissibleTimes.exact
#print axioms TrialChoice.segments
#print axioms TrialChoice.stopped
#print axioms TrialChoice.assembled_models
#print axioms StripLimit.from_finite_choices
#print axioms StripLimit.finite_reduction
#print axioms TrialChoice.at_band
#print axioms StripLimit.SymmetricSingularity.witness_at
#print axioms trial_reduction

/-- Two actual linear source probes at a common tuned frequency. -/
theorem moving_pair :
    ∃ (R e : ℝ) (φ : ℝ → ℝ) (w : StripProfile (3/2) e φ)
        (σ : Band.Scales (3/2-1) R e), ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ᶠ L : ℝ in atTop, ∃ f : ℝ,
        WeightedStep.FirstTest w σ 14 L 1 f C₁ ∧
        WeightedStep.MovingTest w σ 14 3 L f (1/2) C₂ := by
  obtain ⟨R,e,φ,w,σ,C₁,h1,C₂,h2,hp⟩ :=
    WeightedStep.simultaneous_steps (α := 3/2) (by norm_num) (by norm_num) 14 (le_refl 3)
  refine ⟨R,e,φ,w,σ,C₁,h1,C₂,h2,?_⟩
  filter_upwards [hp] with L hL
  obtain ⟨hL,f,x,y,_,_,_,_,hf,hm⟩ := hL
  exact ⟨f,hf 1 ⟨le_rfl,one_le_pow₀ (by linarith : 1 ≤ L)⟩,hm (1/2) (by norm_num [mem_Ioc])⟩

#print axioms WeightedStep.simultaneous_steps
#print axioms moving_pair
