/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepInverse

@[expose] public section

/-!
# Every horizontal moment of the selected initial graph

No count of low-frequency lattice points is needed. The same response
controls all orders in the initial spatial variables, even though the
space of potentials has only the prescribed fixed total order.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid)
open Band (Scales density)
open Propagator.StripProfile (traceDegree)

variable {α ε R s L P f Q S H K : ℝ} {φ : ℝ → ℝ} {M b c : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem moving_weights (α S : ℝ) (b c : ℕ) (hL : 1 ≤ L) (hQ : 0 < Q) (hH : 0 ≤ H) :
    Monotone (movingV L Q H S b) ∧ (∀ r, 0 < movingV L Q H S b r) ∧
      (∀ j, Monotone (movingJ α L Q H S c j)) ∧ (∀ j r, 0 < movingJ α L Q H S c j r) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 0 < 1/L^78 := by positivity
  have hη := (jetRatio_bounds hL α).1
  have ht : 0 < earlyWeight L Q H S b := by unfold earlyWeight amplitude; positivity
  exact ⟨energyWeight_mono hr.le hH _ _,
    fun _ => ht.trans_le (energyWeight_ge hr.le _ _ _ _),
    jetWeight_mono hr.le hH hη _ _,jetWeight_pos hr (pow_pos hQ c) hη _ _⟩

theorem moving_nonnegative (hL : 1 ≤ L) (hQ : 0 < Q) (hH : 0 ≤ H) (P f S : ℝ) (b c : ℕ)
    (k : ℝ) (X : Course ε M (-(Q^2))) :
    0 ≤ graphEnergy (energyMap w σ M) (movingRadius f P Q S) (movingV L Q H S b) k X ∧
    ∀ j ≤ M, 0 ≤ graphJets (movingRadius f P Q S) (movingJ α L Q H S c) k X j := by
  obtain ⟨hv,hv₀,hj,hj₀⟩ := moving_weights α S b c hL hQ hH
  have ht := left_mem_Icc.mpr (neg_nonpos.mpr (sq_nonneg Q))
  have hρ : ContinuousOn (movingRadius f P Q S) (Icc (-(Q^2)) 0) :=
    (movingRadius_continuous _ _ _ _).continuousOn
  constructor
  · have h := (energy_control (energyMap w σ M) (abs_nonneg k) ht hρ (hv.monotoneOn _)
      (hv₀ _) X).1
    simpa only [graphEnergy,pathSup,abs_abs] using h
  · intro j _
    have h := (jet_control (w := movingJ α L Q H S c) (j := j) (abs_nonneg k) ht hρ
      ((hj j).monotoneOn _) (hj₀ j _) X).1
    simpa only [graphJets,pathSup,abs_abs] using h

theorem mass_summable (G : Grid) (K : ℝ) (F : Family ε M s) (N : ℤ → Course ε M s)
    (L P f Q S H : ℝ) (b c : ℕ) :
    Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j)
      (latticePath G K F N (-(Q^2)) j)) := by
  have hz (j : ℤ) (hj : j ∉ (labels_finite G K).toFinset) :
      movingMass w σ L P f Q S H b c (G.freq j) (latticePath G K F N (-(Q^2)) j) = 0 := by
    rw [lattice_out G K F N (by simpa using hj : j ∉ labels G K),movingMass,
      integrand_zero (neg_nonpos.mpr (sq_nonneg Q))]
  exact summable_of_ne_finset_zero hz

variable [IsProbabilityMeasure (density φ)]

set_option maxHeartbeats 1100000 in
theorem lattice_initial (m M : ℕ) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      let d := traceDegree α m ⌈E⌉₊
      ∀ {s f S : ℝ} {lam B : ℝ → ℝ}, 0 < f → 0 < S →
      ∀ hT : TimeChange.Evolution s Q S f E lam B,
      ∀ {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
        {F : Family ε M s},
        (∀ k, 0 < k → ∀ N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f S k N (F k N)) →
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) → (∀ N, F 0 N = 0) →
        (∀ k N, 7/2 < |k| → extend (F k N) s = 0) →
        ∀ (G : Grid) (K : ℝ) (N : ℤ → Course ε M s),
        ∃ x : ℤ → Jet (domain ε) m,
          (∀ j, w.embed m (x j) = w.embed M (extend (projected G K F N j) s)) ∧
          (∀ j, 7/2 < |G.freq j| → x j = 0) ∧
          ∀ (r b c : ℕ) {P H : ℝ}, 0 < P → 0 ≤ H →
          let X := latticePath G K F N (-(Q^2))
          Summable (fun j => (1+|G.freq j|)^r * ‖x j‖) ∧
          (∑' j, (1+|G.freq j|)^r * ‖x j‖) ≤
            ((9/2)^r * (Q^d * earlyWeight L Q H S b) * L^5) *
              ∑' j, movingMass w σ L P f Q S H b c (G.freq j) (X j) := by
  classical
  filter_upwards [moving_smooth_trace w σ m M E,eventually_ge_atTop 1] with L htr hL
  intro Q d s f S lam B hf hS hT U Y F hi hb h₀ hz G K N
  have hs : -(Q^2) ≤ s := by linarith only [(neg_le_abs s).trans hT.length]
  have hstart : s < -S := by linarith only [hT.start,hS]
  have ht (j : ℤ) : SmoothTrace w (Q^d) m (extend (projected G K F N j) s) := by
    by_cases hj : j ∈ labels G K
    · rw [projected_in G K F N hj]
      exact htr hS hT hi hb h₀ _ _
    · rw [projected_out G K F N hj,extend_zero,Pi.zero_apply]
      exact SmoothTrace.zero _ _ _
  unfold SmoothTrace at ht
  choose x hx hbound using ht
  have hcut (j : ℤ) (hj : 7/2 < |G.freq j|) : x j = 0 := by
    apply w.embed_injective m
    rw [hx,lattice_high G K F N hz j hj,map_zero,map_zero]
  refine ⟨x,hx,hcut,?_⟩
  intro r b c P H hp hH X
  have hL₀ := zero_lt_one.trans_le hL
  have hQ : 0 < Q := scaleQ_pos L
  have hω : 0 < earlyWeight L Q H S b := by unfold earlyWeight amplitude; positivity
  refine trace_sum (F := X) (ξ := G.freq) (a := r) (T := Q^d * earlyWeight L Q H S b)
    (ι := energyMap w σ M) (ρ := movingRadius f P Q S) (v := movingV L Q H S b)
    (w := movingJ α L Q H S c) (t := fun j => ‖x j‖) hL (by positivity)
    (mass_summable w σ G K F N L P f Q S H b c)
    (fun j => moving_nonnegative w σ hL hQ hH P f S b c _ _)
    (fun _ => norm_nonneg _) (fun j hj => by rw [hcut j hj,norm_zero]) ?_
  intro j _
  have h := moving_start w σ hs hstart hL₀ hQ hS hf hp hH b (G.freq j) (projected G K F N j)
  exact (hbound j).trans ((mul_le_mul_of_nonneg_left h (pow_nonneg hQ.le d)).trans_eq
    (mul_assoc _ _ _).symm)

end GsqgSingular.WeightedStep
