/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepPositive

@[expose] public section

/-!
# Signed moving response, independent of the lattice and the cap

The estimate is made before restriction to a finite set of modes.
For a selected mode the cap equals its ordinary absolute frequency.
The mean of the potential can be nonzero, but its response vanishes.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R s L P f Q S H C D k a i : ℝ} {φ : ℝ → ℝ} {M b c : ℕ} {A : ℕ → ℝ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem moving_zero (hL : 1 ≤ L) (hp : 1 ≤ P) (hQ : 0 < Q) (hS : 0 < S)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {N : Course ε M s}
    (hN : MovingSource w L P f Q S H b c 0 a i A N) :
    MovingEstimates w σ L P f Q S H b c C D 0 a i A (0 : Course ε M s) := by
  have : Nonempty (Icc (-(Q^2)) 0) := ⟨⟨_,left_mem_Icc.mpr (neg_nonpos.mpr (sq_pos_of_pos hQ).le)⟩⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hp₀ := zero_lt_one.trans_le hp
  let ρ := movingRadius f P Q S
  let E := graphEnergy (u := -(Q^2)) (energyMap w σ M) ρ (movingV L Q H S b) 0
  let J := graphJets (E := domain ε) (M := M) (u := -(Q^2)) ρ (movingJ α L Q H S c) 0
  have he : E 0 = 0 := by simp [E,graphEnergy,pathSup,Set.range_const]
  have hj : J 0 = (fun _ => 0) := by
    funext j
    simp [J,graphJets,pathSup,Set.range_const]
  obtain ⟨ha,hi,hg⟩ := hN.1
  change LinearEstimates M L P S C D 0 a i
    (E (common (-(Q^2)) (0 : Course ε M s))) A (J (common (-(Q^2)) (0 : Course ε M s)))
  rw [common_zero,he,hj]
  refine ⟨hN.1,⟨le_rfl,fun _ _ => le_rfl⟩,?_,?_⟩
  · have hc := zero_le_one.trans (linearCost_one hL hp 0)
    positivity
  · intro j hj'
    have hn := hg j hj'
    rw [Finset.sum_const_zero]
    exact add_nonneg (add_nonneg (by simp) (mul_nonneg (by positivity) hn)) (mul_nonneg hD hi)

theorem moving_signed_estimate (F : PositiveFamily ε M s)
    (hL : 1 ≤ L) (hp : 1 ≤ P) (hQ : 0 < Q) (hS : 0 < S)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : ∀ k hk N, MovingSource w L P f Q S H b c k a i A N →
      MovingEstimates w σ L P f Q S H b c C D k a i A (F k hk N))
    {N : Course ε M s} (hN : MovingSource w L P f Q S H b c k a i A N) :
    MovingEstimates w σ L P f Q S H b c C D k a i A (signed F k N) := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [signed_neg F hk]
    have h := MovingEstimates.neg σ (he _ (neg_pos.mpr hk) _ hN.neg)
    simpa only [neg_neg] using h
  · subst k; rw [signed_zero]
    exact moving_zero w σ hL hp hQ hS hC hD hN
  · rw [signed_pos F hk]
    exact he _ hk N hN

variable [IsProbabilityMeasure (density φ)]

set_option maxHeartbeats 1200000 in
/-- The raw signed solution. Both the Hilbert energy and all the
weighted vertical components are bounded for the same choice of F. -/
theorem moving_jet (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
      ∀ {s c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
      ∃ F : ℝ → Course ε M s → Course ε M s,
        (∀ k N, IsResponse w (clockSchedule hT (scaleQ_pos L)) k N (F k N)) ∧
        (∀ k, 0 < k → ∀ N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f (duration c₀ f L) k N (F k N)) ∧
        (∀ k N N', F k (N-N') = F k N - F k N') ∧
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ N, F 0 N = 0) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) s = 0) ∧
        (∀ k N, ∀ {P a i : ℝ} {c : ℕ} {A : ℕ → ℝ}, P ∈ Icc 1 (L^20) →
          movingFloor α E M b ≤ c →
          MovingSource w L P f (scaleQ L) (duration c₀ f L) (growth f L) b c k a i A N →
          MovingEstimates w σ L P f (scaleQ L) (duration c₀ f L) (growth f L)
            b c C (scaleQ L^(earlyExp E b)) k a i A (F k N)) := by
  obtain ⟨C,hC,hop⟩ := moving_positive w σ M E b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hop,eventually_ge_atTop 1] with L hop' hL
  intro f hf
  obtain ⟨U,Y,hu⟩ := hop' hf
  refine ⟨U,Y,?_⟩
  intro s c₀ lam B hc hT
  obtain ⟨F,he,hi,hest⟩ := hu hc hT
  have hS := (scale_duration (hf.pos σ w.bump.profile) hL hc).1
  have hs : s ≤ 0 := by linarith only [hT.start,hS]
  refine ⟨signed F,signed_response F he,?_,signed_sub F ?_,signed_conj F,signed_odd F ?_,
    signed_zero F,signed_high F ?_,?_⟩
  · intro k hk N
    rw [signed_pos F hk]
    exact hi k hk N
  · intro k hk
    exact moving_sub hs (he k hk) (hi k hk)
  · intro k hk N hN
    exact response_odd w σ hs hk.le (he k hk N) hN ((hi k hk N).odd hN)
  · exact fun k hk N => (hi k hk N).1
  · intro k N P a i c A hp hfloor hN
    exact moving_signed_estimate w σ F hL hp.1 (scaleQ_pos L) hS hC.le
      (pow_nonneg (scaleQ_pos L).le _) (fun k hk N => hest k hk N hp hfloor) hN

end GsqgSingular.WeightedStep
