/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstJet
public import GsqgSingular.WeightedStepSigned

@[expose] public section

/-!
# The first-strip linear step on the entire horizontal lattice

The response acts at every real frequency. Its signed restriction to
any grid has the same constants, and it can be subtracted before taking
any norms. The regularity constants on the initial slice are chosen
before the large parameter or the size of the grid.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (density Scales)

variable {α ε R a L P f k C : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem first_zero_estimate (hL : 1 ≤ L) (hp : 1 ≤ P) (hC : 0 ≤ C) (f : ℝ)
    (N : Course ε M (-(L^40))) :
    FirstEstimates w σ L P f C 0 N 0 := by
  have : Nonempty (Icc (-(L^40)) 0) := ⟨⟨_,left_mem_Icc.mpr (first_time L)⟩⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hp₀ := zero_lt_one.trans_le hp
  let ρ := firstRadius f P (L^40)
  let W := firstJetWeight (jetRatio α L) (1/L^78)
  let E := graphEnergy (u := -(L^40)) (energyMap w σ M) ρ (fun _ => 1/L^78) 0
  let J := graphJets (E := domain ε) (M := M) (u := -(L^40)) ρ W 0
  have he : E 0 = 0 := by simp [E,graphEnergy,pathSup,Set.range_const]
  have hj : J 0 = (fun _ => 0) := by
    funext j
    simp [J,graphJets,pathSup,Set.range_const]
  have hρ : ContinuousOn ρ (Icc (-(L^40)) 0) := (firstRadius_continuous _ _ _).continuousOn
  have hb : 0 ≤ L^78 * E N :=
    (first_energy_source (energyMap w σ M) hL₀ le_rfl ρ hρ N).1
  have hg : ∀ j ≤ M, 0 ≤ L^78 * J N j :=
    (first_jet_source (α := α) hL le_rfl ρ hρ N).1
  change LinearEstimates M L P (L^40) C 0 0 (L^78*E N) 0 (E 0)
    (fun j => L^78 * J N j) (J 0)
  rw [he,hj]
  refine ⟨⟨hb,le_rfl,hg⟩,⟨le_rfl,fun _ _ => le_rfl⟩,?_,?_⟩
  · have hc := zero_le_one.trans (linearCost_one hL hp 0)
    positivity
  · intro j hj'
    have hn := hg j hj'
    rw [Finset.sum_const_zero]
    exact add_nonneg (add_nonneg (by simp) (mul_nonneg (by positivity) hn)) (by simp)

theorem signed_estimate (F : PositiveFamily ε M (-(L^40)))
    (hL : 1 ≤ L) (hp : 1 ≤ P) (hC : 0 ≤ C)
    (he : ∀ k hk N, FirstEstimates w σ L P f C k N (F k hk N))
    (k : ℝ) (N : Course ε M (-(L^40))) :
    FirstEstimates w σ L P f C k N (signed F k N) := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [signed_neg F hk]
    have h : FirstEstimates w σ L P f C (- -k) N
        (barPath (F (-k) (neg_pos.mpr hk) (barPath N))) :=
      first_linear_neg (bar_energyMap w σ) (he _ _ (barPath N))
    rwa [neg_neg] at h
  · subst k; rw [signed_zero]
    exact first_zero_estimate w σ hL hp hC f N
  · rw [signed_pos F hk]
    exact he _ _ _

variable [IsProbabilityMeasure (density φ)]

def firstTraceCost (n : ℕ) := (first_lift w σ n).choose

theorem firstTraceCost_one (n : ℕ) : 1 ≤ firstTraceCost w σ n :=
  (first_lift w σ n).choose_spec.1

theorem firstSeed_difference (ha : a ≤ 0) (f k : ℝ)
    (U : Graph (density φ) →L[ℝ] Graph (density φ)) (N N' : Course ε M a) :
    firstSeed σ w.bump.profile f k U (embed_integrable w ha (N-N')) =
    firstSeed σ w.bump.profile f k U (embed_integrable w ha N) -
    firstSeed σ w.bump.profile f k U (embed_integrable w ha N') := by
  have he {F G : ℝ → FullGraph (density φ)}
      (hF : IntervalIntegrable F volume a 0) (hG : IntervalIntegrable G volume a 0)
      (eq : F = G) :
      firstSeed σ w.bump.profile f k U hF = firstSeed σ w.bump.profile f k U hG := by
    subst G; rfl
  rw [firstSeed_sub σ w.bump.profile ha]
  apply he
  funext r
  rw [extend_sub,Pi.sub_apply,map_sub]

set_option maxHeartbeats 1000000 in
/-- The first-strip version of the weighted linear theorem. Both the
selection and the equation are fixed before taking differences. -/
theorem first_jet (M : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {P f : ℝ}, P ∈ Icc 1 (L^20) →
      ∀ hf : Tuned (density φ) (α-1) R (1/L^40) f,
      ∃ F : ℝ → Course ε M (-(L^40)) → Course ε M (-(L^40)),
        (∀ k N, FirstEstimates w σ L P f C k N (F k N)) ∧
        (∀ k N, IsResponse w (Schedule.frozen (-(L^40)) 0 f 0
          (hf.pos σ w.bump.profile).le le_rfl) k N (F k N)) ∧
        (∀ k N N', F k (N-N') = F k N - F k N') ∧
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ N, F 0 N = 0) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) (-(L^40)) = 0) ∧
        (∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) (-(L^40)))) := by
  classical
  obtain ⟨C,hC,hpos⟩ := first_positive w σ M
  refine ⟨C,hC,?_⟩
  filter_upwards [hpos,eventually_ge_atTop 1] with L hpL hL
  intro P f hp hf
  have hf₀ := hf.pos σ w.bump.profile
  have ht := first_time L
  choose U Y hU using fun k (hk : 0 < k) =>
    choice_exists σ w.bump.profile (mul_pos hf₀ hk) (f*(1/L^40))
  choose F he hs hi using fun k (hk : 0 < k) => hpL hp hf hk (hU k hk)
  refine ⟨signed F,signed_estimate w σ F hL hp.1 hC.le he,signed_response F hs,
    signed_sub F ?_,signed_conj F,signed_odd F ?_,signed_zero F,signed_high F ?_,?_⟩
  · intro k hk N N'
    apply IsResponse.unique ht (hs k hk _) ((hs k hk N).sub (hs k hk N'))
    apply w.embed_injective M
    rw [extend_sub,Pi.sub_apply,map_sub,hi,hi,hi]
    exact firstSeed_difference w σ ht _ _ _ _ _
  · intro k hk N hN
    apply response_odd w σ ht hk.le (hs k hk N) hN
    rw [hi]
    exact firstSeed_odd σ w.bump.profile ht _ _ _ _ (even_forcing w hN)
  · intro k hk N hc
    apply w.embed_injective M
    rw [hi,firstSeed_high σ w.bump.profile hc,map_zero]
  · intro n
    apply signed_trace F
    intro k hk N
    obtain ⟨x,hx,hb⟩ := (first_lift w σ n).choose_spec.2 ht (mul_pos hf₀ hk)
      (hU k hk) (embed_integrable w ht N)
    refine ⟨x,hx.trans (hi k hk N).symm,?_⟩
    rw [hi,← hx]
    exact hb

end GsqgSingular.WeightedStep
