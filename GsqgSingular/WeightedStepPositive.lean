/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepChoice

@[expose] public section

/-!
# Positive-frequency operator on a moving strip

The projection and terminal vector are selected for every positive mode
before the clock, its initial time, and the potential are supplied. This
order of quantifiers permits comparison of two moving strips.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (traceDegree)
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

set_option maxHeartbeats 1100000 in
theorem positive_family (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
      ∀ {s c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
      ∃ F : PositiveFamily ε M s,
        (∀ k hk N, IsResponse w (clockSchedule hT (scaleQ_pos L)) k N (F k hk N)) ∧
        (∀ k hk N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f (duration c₀ f L) k N (F k hk N)) ∧
        (∀ k hk N, ∀ {P a i : ℝ} {c : ℕ} {A : ℕ → ℝ}, P ∈ Icc 1 (L^20) →
          MovingSource w L P f (scaleQ L) (duration c₀ f L) (growth f L) b c k a i A N →
          EnergyEstimate w σ L P f (scaleQ L) (duration c₀ f L) (growth f L)
            b C (scaleQ L^(earlyExp E b)) k a i (F k hk N)) := by
  classical
  obtain ⟨C₁,h₁,hlow⟩ := selected_low_energy w σ M E b hb
  obtain ⟨C₂,_,hhigh⟩ := selected_high_energy w σ M E b
  refine ⟨max C₁ C₂,h₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hlow,hhigh,clock_trace w σ M E,eventually_ge_atTop 1]
    with L hl hh ht hL
  intro f hf
  choose U' Y' _ hchoice using fun k (hk : k ∈ Ioc (0:ℝ) (7/2)) => hl hf hk
  let U (k : ℝ) := if hk : k ∈ Ioc (0:ℝ) (7/2) then U' k hk else 0
  let Y (k : ℝ) := if hk : k ∈ Ioc (0:ℝ) (7/2) then Y' k hk else 0
  refine ⟨U,Y,?_⟩
  intro s c₀ lam B hc hT
  let T := clockSchedule hT (scaleQ_pos L)
  let D := duration c₀ f L
  have hD : 0 < D := (scale_duration (hf.pos σ w.bump.profile) hL hc).1
  have hs : s ≤ 0 := by linarith only [show s < -2*D from hT.start,hD]
  have hsel (k : ℝ) (hk : 0 < k) (N : Course ε M s) : ∃ X : Course ε M s,
      IsResponse w T k N X ∧ MovingInitial w σ T (U k) (Y k) L f D k N X ∧
        ∀ {P a i : ℝ} {c : ℕ} {A : ℕ → ℝ}, P ∈ Icc 1 (L^20) →
          MovingSource w L P f (scaleQ L) D (growth f L) b c k a i A N →
          EnergyEstimate w σ L P f (scaleQ L) D (growth f L)
            b (max C₁ C₂) (scaleQ L^(earlyExp E b)) k a i X := by
    rcases lt_or_ge (7/2) k with hk'|hk'
    · obtain ⟨X,hX,h₀⟩ := response_exists w T hs k N 0
      refine ⟨X,hX,⟨fun _ => h₀,fun h => (hk'.not_ge h).elim⟩,?_⟩
      intro P a i c A hp hN
      exact energy_enlarge w σ hL hp.1 hN.1.1 (le_max_right _ _)
        (hh hf hc hT hk' hX h₀ hp hN)
    · have hband : k ∈ Ioc (0:ℝ) (7/2) := ⟨hk,hk'⟩
      obtain ⟨v,hv⟩ := hchoice k hband hc hT
      obtain ⟨x,hx,_⟩ := ht hD hT v (embed_integrable w hs N)
      obtain ⟨X,hX,h₀⟩ := response_exists w T hs k N x
      have hi : LowInitial w σ v N X := (congrArg (w.embed M) h₀).trans hx
      refine ⟨X,hX,⟨fun h => (hk'.not_gt h).elim,?_⟩,?_⟩
      · intro _
        simp only [U,Y,dite_eq_left hband]
        exact ⟨v,hi⟩
      · intro P a i c A hp hN
        exact energy_enlarge w σ hL hp.1 hN.1.1 (le_max_left _ _)
          (hv hX hi hp.1 hN)
  choose F hF hi he using hsel
  exact ⟨F,hF,hi,he⟩

/-- The exponents that enter the moving linear theorem. Increasing either
threshold is harmless provided the vertical floor is recomputed after
choosing the energy exponent. -/
def movingFloor (α E : ℝ) (M b : ℕ) := jetFloor α E M (traceDegree α M ⌈E⌉₊) b

set_option maxHeartbeats 1100000 in
theorem moving_positive (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
      ∀ {s c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
      ∃ F : PositiveFamily ε M s,
        (∀ k hk N, IsResponse w (clockSchedule hT (scaleQ_pos L)) k N (F k hk N)) ∧
        (∀ k hk N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f (duration c₀ f L) k N (F k hk N)) ∧
        (∀ k hk N, ∀ {P a i : ℝ} {c : ℕ} {A : ℕ → ℝ}, P ∈ Icc 1 (L^20) →
          movingFloor α E M b ≤ c →
          MovingSource w L P f (scaleQ L) (duration c₀ f L) (growth f L) b c k a i A N →
          MovingEstimates w σ L P f (scaleQ L) (duration c₀ f L) (growth f L)
            b c C (scaleQ L^(earlyExp E b)) k a i A (F k hk N)) := by
  obtain ⟨C₁,hC₁,hpos⟩ := positive_family w σ M E b hb
  obtain ⟨C₂,_,hjet⟩ := moving_vertical w σ M E (traceDegree α M ⌈E⌉₊) b
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hpos,hjet,initial_bound w σ E M,eventually_ge_atTop 1]
    with L hsel hv hs₀ hL
  intro f hf
  obtain ⟨U,Y,hu⟩ := hsel hf
  refine ⟨U,Y,?_⟩
  intro s c₀ lam B hc hT
  obtain ⟨F,hF,hi,he⟩ := hu hc hT
  refine ⟨F,hF,hi,?_⟩
  intro k hk N P a i c A hp hfloor hN
  have hD := (scale_duration (hf.pos σ w.bump.profile) hL hc).1
  have hs : s ≤ 0 := by linarith only [hD,hT.start]
  have hX := response_solves_for w hs (hF k hk N) (G := extend N) (fun _ _ => rfl)
  have hx := hs₀ hD hT (hi k hk N)
  have h := hv hf hc hp hk hfloor hT hN hX hx (hi k hk N).1 (he k hk N hp hN)
  rw [curve_extend] at h
  exact h

end GsqgSingular.WeightedStep
