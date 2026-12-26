module

public import GsqgSingular.PropagatorWaveClock

@[expose] public section

/-! # Principal wave in the physical graph space (ev:wavebounds)

For a fixed vertical order, choose the lifted frozen graph once and
use it for every allowed time change. The estimate holds for every
homogeneous trajectory satisfying the initial line and the energy
bounds of the normalized principal wave.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales Space density)
open Hyperplane (FullGraph WaveBounds Tuned graphMap graphFlat growing modeTerminal
  atFrequency principal_choice mode_eigenpair mode_sigma scaleQ scaleMu scaleQ_pos
  scaleQ_ge_one radius clockSchedule clock_bound clock_join scale_duration clock_window)
open FirstScale (duration)
open scoped RealInnerProductSpace

variable {α ε R c₀ : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem principal_jet (M : ℕ) (E : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ G : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {l : ℝ} {x y : Space (density φ)} (z : ℝ),
      Tuned (density φ) (α-1) R (scaleMu L) l → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y →
      let g := graphMap σ w.bump.profile (z • growing x y)
      ‖g‖ ≤ Real.sqrt 2 →
      ∃ u : Jet (domain ε) M, w.embed M u = g ∧ ‖u‖ ≤ G ∧
        w.graphMatrix M (l,0) u = (l*scaleMu L) • u ∧
        ∀ {a : ℝ} {lam B : ℝ → ℝ}
          (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B),
          let S := clockSchedule v (scaleQ_pos L)
          let T := duration c₀ l L
          let Q := scaleQ L
          let ρ := radius (l*scaleMu L) ((L^78)⁻¹)
          ∀ (X : ℝ → FullGraph (density φ)),
            S.GraphSolution (α-1) 1 0 a (X a) X →
            (∃ c : ℂ, X a = c • graphFlat σ w.bump.profile
              (S.normalGraph σ w.bump.profile zero_le_one (modeTerminal x y) a)) →
            WaveBounds a (-2*T) (-T) Q (Q^(30*⌈E⌉₊+200)) ρ g X →
            ∃ Y, Solves (w.jetField S M 1) 0 a 0 a (Y a) Y ∧
              (∀ r ∈ Icc a 0, w.embed M (Y r) = X r) ∧
              WaveJetBounds a (-2*T) (-T) Q (waveDegree α M ⌈E⌉₊) ρ u Y := by
  obtain ⟨K,hK,hf⟩ := w.frozen_trace σ M
  let G := K * Real.sqrt 2
  refine ⟨G,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),w.ev_trace_line σ M ⌈E⌉₊,w.wave_clock σ M E G hc]
    with L hL ht hw
  intro l x y z hl hx hm g hg
  have hl₀ := hl.pos σ w.bump.profile
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have he₀ : atFrequency σ w.bump.profile l 0 (growing x y) =
      (l*scaleMu L) • growing x y :=
    (mode_eigenpair σ w.bump.profile hl₀ le_rfl hl.small.1 hx' hm).grow
  have he : atFrequency σ w.bump.profile l 0 (z • growing x y) =
      (l*scaleMu L) • (z • growing x y) := by rw [map_smul,he₀,smul_comm]
  obtain ⟨u,hu,hku⟩ := hf hl₀.ne' _ he
  have hv : w.embed M u = g := hu
  have hgu : ‖w.embed M u‖ ≤ Real.sqrt 2 := (congrArg norm hv).trans_le hg
  have hG : ‖u‖ ≤ G := hku.trans (mul_le_mul_of_nonneg_left hgu (zero_le_one.trans hK))
  have heu := w.lift_eigen σ he hu
  refine ⟨u,hv,hG,heu,?_⟩
  intro a lam B v S T Q ρ X hX hline henergy
  have hT : 0 < T := (scale_duration hl₀ hL hc).1
  have ha : a ≤ 0 := by linarith only [v.start,(scale_duration hl₀ hL hc).1]
  have hlen : 0-a ≤ Q^2 := by rw [zero_sub]; exact (neg_le_abs a).trans v.length
  have hb := clock_bound v (scaleQ_ge_one L) hT.le
  have W := clock_window σ w.bump.profile hl hL hc v (clock_join hl₀ hL hc)
    (by constructor <;> norm_num : (1:ℝ) ∈ Ioc (0:ℝ) (7/2)) (principal_choice hl.small.1 hx hm)
  have hσ : l*scaleMu L ≤ Band.sigma (density φ) (α-1) (l*1) 0 := by
    rw [mul_one,mode_sigma σ w.bump.profile hl₀ hl.small.1 hx hm]
  obtain ⟨c,hc'⟩ := hline
  have heq := w.normalPath_eq σ W hσ
  rw [← heq] at hc'
  obtain ⟨x₀,hx₀,hi⟩ := ht W hlen hb c
  have hex := hx₀.trans hc'.symm
  rw [← hc'] at hi
  obtain ⟨Y,hY,hXY⟩ := w.homogeneous_lift σ S zero_le_one ha hex hX
  refine ⟨Y,?_,hXY,?_⟩
  · rw [hY.2.1]
    exact hY
  rw [← hv] at henergy
  exact hw hl v hY heu hG hgu henergy hXY hi

end GsqgSingular.Propagator.StripProfile
