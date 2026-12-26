/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepMoving

@[expose] public section

/-!
# Initial traces and the gain of one horizontal frequency at the origin

The trace order may be higher than the source order. The strengthened
small-frequency bound is independent of the late source. It also
holds at zero, where both sides vanish.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (traceDegree)
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R s u k f L P Q S H : ℝ} {φ : ℝ → ℝ} {M b : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem common_start (hs : u ≤ s) (hu : u ≤ 0) {ρ v : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc u 0)) (hρ₀ : 0 ≤ ρ u)
    (hv : MonotoneOn v (Icc u 0)) (hv₀ : 0 < v u)
    (k : ℝ) (X : Course ε M s) :
    ‖w.embed M (extend X s)‖ ≤
      v u * graphEnergy (energyMap w σ M) ρ v k (common u X) := by
  have ht := left_mem_Icc.mpr hu
  have h := (energy_control (energyMap w σ M) (abs_nonneg k) ht hρ hv hv₀ (common u X)).2
  have he : graphEnergy (energyMap w σ M) ρ v |k| (common u X) =
      graphEnergy (energyMap w σ M) ρ v k (common u X) := by
    simp only [graphEnergy,pathSup,abs_abs]
  rw [he,sqrt_energyMap,common_extend X ht,max_eq_left hs,mul_comm _ (v u)] at h
  refine le_trans ?_ h
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ₀ (abs_nonneg k)))
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))

theorem moving_start (hs : -(Q^2) ≤ s) (ht : s < -S) (hL : 0 < L)
    (hQ : 0 < Q) (hS : 0 < S) (hf : 0 < f) (hp : 0 < P) (hH : 0 ≤ H) (b : ℕ)
    (k : ℝ) (X : Course ε M s) :
    ‖w.embed M (extend X s)‖ ≤ earlyWeight L Q H S b *
      graphEnergy (energyMap w σ M) (movingRadius f P Q S) (movingV L Q H S b) k
        (common (-(Q^2)) X) := by
  have hu := neg_nonpos.mpr (sq_nonneg Q)
  have he : movingV L Q H S b (-(Q^2)) = earlyWeight L Q H S b :=
    ite_eq_left (hs.trans_lt ht)
  have hv : MonotoneOn (movingV L Q H S b) (Icc (-(Q^2)) 0) :=
    (energyWeight_mono (by positivity) hH _ _).monotoneOn _
  have hr : 0 < movingV L Q H S b (-(Q^2)) := by
    rw [he]; unfold earlyWeight amplitude; positivity
  have hρ := (movingRadius_bounds hf hp hQ hS (hs.trans ht.le) (left_mem_Icc.mpr hu)).1
  have hρ' : 0 ≤ movingRadius f P Q S (-(Q^2)) := le_trans (by unfold baseRadius; positivity) hρ
  have h := common_start w σ hs hu (movingRadius_continuous _ _ _ _).continuousOn
    hρ' hv hr k X
  rwa [he] at h

variable [IsProbabilityMeasure (density φ)]

theorem moving_smooth_trace (m M : ℕ) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s f S : ℝ} {lam B : ℝ → ℝ},
      0 < S → ∀ hT : TimeChange.Evolution s (scaleQ L) S f E lam B,
      ∀ {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
        {F : ℝ → Course ε M s → Course ε M s},
        (∀ k, 0 < k → ∀ N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f S k N (F k N)) →
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) → (∀ N, F 0 N = 0) →
        ∀ k N, SmoothTrace w (scaleQ L^(traceDegree α m ⌈E⌉₊)) m (extend (F k N) s) := by
  filter_upwards [initial_trace (M := M) w σ m E] with L h
  intro s f S lam B hS hT U Y F hi hb h₀ k N
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have he := hb (-k) (barPath N)
    rw [neg_neg,barPath_barPath] at he
    rw [he,extend_bar,Function.comp_apply,barMap_apply]
    exact (h hS hT (hi _ (neg_pos.mpr hk) _)).bar
  · subst k
    rw [h₀,extend_zero,Pi.zero_apply]
    exact SmoothTrace.zero _ _ _
  · exact h hS hT (hi k hk N)

set_option maxHeartbeats 700000 in
theorem moving_tiny_energy (M : ℕ) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {s f S : ℝ} {lam B : ℝ → ℝ},
      0 < S → ∀ hT : TimeChange.Evolution s Q S f E lam B,
      ∀ {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
        {F : ℝ → Course ε M s → Course ε M s},
        (∀ k, 0 < k → ∀ N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f S k N (F k N)) →
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) → (∀ N, F 0 N = 0) →
        ∀ {k P H a i : ℝ} {b c : ℕ} {A : ℕ → ℝ} {N : Course ε M s},
          0 < P → |k| ≤ Q⁻¹ →
          MovingSource w L P f Q S H b c k a i A N →
          ‖w.embed M (extend (F k N) s)‖ ≤
            Q^(31*⌈E⌉₊+201) * |k| * earlyWeight L Q H S b * i := by
  filter_upwards [moving_tiny (M := M) w σ ⌈E⌉₊] with L h
  intro Q s f S lam B hS hT U Y F hi hb h₀ k P H a i b c A N hp hk hN
  have hs : -(Q^2) ≤ s := by linarith only [(neg_le_abs s).trans hT.length]
  have hlen : 0-s ≤ Q^2 := by rw [zero_sub]; exact (neg_le_abs s).trans hT.length
  have hq : Q⁻¹ ≤ 7/2 := by
    have hu := (inv_anti₀ zero_lt_one (scaleQ_ge_one L)).trans_eq inv_one
    exact hu.trans (by norm_num)
  have ht {z : ℝ} {N' : Course ε M s} (hz : 0 < z) (hz' : z ≤ Q⁻¹)
      (hn : MovingSource w L P f Q S H b c z a i A N') :
      ‖w.embed M (extend (F z N') s)‖ ≤ Q^(31*⌈E⌉₊+201) * z * earlyWeight L Q H S b * i := by
    obtain ⟨v,hv⟩ := (hi z hz N').2 (hz'.trans hq)
    exact h v hlen (clock_bound hT (scaleQ_ge_one L) hS.le) hs hS hp hz' hn hv
  rcases lt_trichotomy k 0 with hk'|hk'|hk'
  · rw [abs_of_neg hk'] at hk ⊢
    have he := hb (-k) (barPath N)
    rw [neg_neg,barPath_barPath] at he
    rw [he,extend_bar,Function.comp_apply,barMap_apply,embed_bar_norm]
    exact ht (neg_pos.mpr hk') hk hN.neg
  · subst k
    simp only [h₀,extend_zero,Pi.zero_apply,map_zero,norm_zero,abs_zero,mul_zero,zero_mul,
      le_refl]
  · rw [abs_of_pos hk'] at hk ⊢
    exact ht hk' hk hN

set_option maxHeartbeats 700000 in
theorem moving_trace_bounds (m M : ℕ) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      let d := traceDegree α m ⌈E⌉₊
      ∀ {s f S : ℝ} {lam B : ℝ → ℝ},
      0 < f → 0 < S → ∀ hT : TimeChange.Evolution s Q S f E lam B,
      ∀ {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
        {F : ℝ → Course ε M s → Course ε M s},
        (∀ k, 0 < k → ∀ N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f S k N (F k N)) →
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) → (∀ N, F 0 N = 0) →
        ∀ {k P H a i : ℝ} {b c : ℕ} {A : ℕ → ℝ} {N : Course ε M s},
          0 < P → 0 ≤ H → MovingSource w L P f Q S H b c k a i A N →
          ∃ x : Jet (domain ε) m, w.embed m x = w.embed M (extend (F k N) s) ∧
            ‖x‖ ≤ Q^d * earlyWeight L Q H S b *
              graphEnergy (energyMap w σ M) (movingRadius f P Q S) (movingV L Q H S b) k
                (common (-(Q^2)) (F k N)) ∧
            (|k| ≤ Q⁻¹ → ‖x‖ ≤ Q^(d+(31*⌈E⌉₊+201)) * |k| * earlyWeight L Q H S b * i) := by
  filter_upwards [moving_smooth_trace w σ m M E,moving_tiny_energy w σ M E,
    eventually_gt_atTop 0] with L htrace htiny hL
  intro Q d s f S lam B hf hS hT U Y F hi hb h₀ k P H a i b c A N hp hH hN
  have hs : -(Q^2) ≤ s := by linarith only [(neg_le_abs s).trans hT.length]
  have hstart : s < -S := by linarith only [hT.start,hS]
  have hQ : 0 < Q := scaleQ_pos L
  have hpow := pow_nonneg hQ.le d
  obtain ⟨x,hx,hbound⟩ := htrace hS hT hi hb h₀ k N
  refine ⟨x,hx,?_,?_⟩
  · have he := moving_start w σ hs hstart hL hQ hS hf hp hH b k (F k N)
    exact hbound.trans ((mul_le_mul_of_nonneg_left he hpow).trans_eq (mul_assoc _ _ _).symm)
  · intro hk
    have he := htiny hS hT hi hb h₀ hp hk hN
    rw [pow_add]
    exact hbound.trans ((mul_le_mul_of_nonneg_left he hpow).trans_eq (by simp only [mul_assoc]; rfl))

end GsqgSingular.WeightedStep
