/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepExamples
public import GsqgSingular.WeightedStepSourceMass
public import GsqgSingular.PropagatorSourceInverse

@[expose] public section

/-!
# Nonvacuity of the estimates on the affine example

Every continuous potential has a finite admissible control on each
mode. In particular the nonzero test responses satisfy the full
hierarchy of weighted estimates.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R s L P f Q S H D C E c₀ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem moving_control (hd : DiscardScale L P f Q S H s D)
    (b c : ℕ) (k : ℝ) (N : Course ε M s) :
    ∃ t ≥ 0, MovingSource w L P f Q S H b c k t t (fun _ => t) N := by
  have h := (capped_iff (le_refl |k|)).mp (capped_control w hd (abs_nonneg k) b c k N)
  exact ⟨_,h.1.1,h⟩

variable [IsProbabilityMeasure (density φ)]

theorem tested_estimates (M : ℕ) (hE : 3 ≤ E) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∀ c₀ ∈ Ioc (0:ℝ) 1,
      let Q := scaleQ L
      let S := duration c₀ f L
      let s := -3*S
      let b := 30*⌈E⌉₊ + 200
      let c := movingFloor α E M b
      ∃ T : TimeChange.Evolution s Q S f E (fun _ => f) (affineShear Q),
      ∃ F : Family ε M s,
        (∀ k N, IsResponse w (clockSchedule T (scaleQ_pos L)) k N (F k N)) ∧
        (∀ k, k ≠ 0 → F k (probe w M s) ≠ 0 ∧ OddCoefficient (F k (probe w M s))) ∧
        (∀ N, F 0 N = 0) ∧
        ∀ P ∈ Icc (1:ℝ) (L^20), ∀ k N,
          ∃ t ≥ 0, MovingSource w L P f Q S (growth f L) b c k t t (fun _ => t) N ∧
            MovingEstimates w σ L P f Q S (growth f L) b c C
              (Q^(earlyExp E b)) k t t (fun _ => t) (F k N) := by
  obtain ⟨C,hC,h⟩ := test_moving w σ M hE
  refine ⟨C,hC,?_⟩
  filter_upwards [h,discard_clock (w := w) σ E] with L ht hd
  intro f hf c₀ hc Q S s b c
  obtain ⟨T,F,he,hb,hp,h₀⟩ := ht hf c₀ hc
  refine ⟨T,F,he,hp,h₀,?_⟩
  intro P hP k N
  have hs : DiscardScale L P f Q S (growth f L) s (Q^earlyExp E b) := by
    rw [growth_eq]
    exact hd hf hc hP.1 T _
  obtain ⟨t,hat,ha⟩ := moving_control w hs b c k N
  exact ⟨t,hat,ha,hb k N hP ha⟩

end GsqgSingular.WeightedStep

