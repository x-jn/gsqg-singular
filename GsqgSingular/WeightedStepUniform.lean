/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepUniformLine
public import GsqgSingular.WeightedStepInitial

@[expose] public section

/-!
# All trace orders at every sufficiently large scale

The order of the source is fixed. The order in the trace estimates
can be prescribed after the scale has been chosen. The gain at very
small frequencies has the same property.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)

variable {α ε R : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem uniform_initial (M : ℕ) (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ,
    ∀ {s D f k : ℝ} {lam B : ℝ → ℝ}, 0 < D →
      ∀ hT : TimeChange.Evolution s (scaleQ L) D f E lam B,
      ∀ {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        {N X : Course ε M s},
        MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) U Y L f D k N X →
        SmoothTrace w (scaleQ L^(d m)) m (extend X s) := by
  obtain ⟨d,hd⟩ := ev_trace_uniform w σ ⌈E⌉₊
  refine ⟨d,?_⟩
  filter_upwards [hd] with L h
  intro m s D f k lam B hD hT U Y N X hi
  rcases lt_or_ge (7/2) k with hk | hk
  · rw [hi.1 hk]; exact SmoothTrace.zero _ _ _

  obtain ⟨v,hv⟩ := hi.2 hk
  have hlen : 0-s ≤ scaleQ L^2 := by
    rw [zero_sub]
    exact (neg_le_abs s).trans hT.length
  unfold SmoothTrace
  unfold LowInitial at hv
  obtain ⟨c,hc⟩ := v.fullPath_initial σ w.bump.profile
    (embed_integrable w (v.join.1.trans v.join.2) N)
  rw [hv,hc]
  exact h m v hlen (clock_bound hT (scaleQ_ge_one L) hD.le) c

theorem moving_uniform_trace (M : ℕ) (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, ∀ {s f S : ℝ} {lam B : ℝ → ℝ},
      0 < S → ∀ hT : TimeChange.Evolution s (scaleQ L) S f E lam B,
      ∀ {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
        {F : ℝ → Course ε M s → Course ε M s},
        (∀ k, 0 < k → ∀ N, MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) (U k) (Y k)
          L f S k N (F k N)) →
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) → (∀ N, F 0 N = 0) →
        ∀ k N, SmoothTrace w (scaleQ L^(d m)) m (extend (F k N) s) := by
  obtain ⟨d,hd⟩ := uniform_initial w σ M E
  refine ⟨d,?_⟩
  filter_upwards [hd] with L h
  intro m s f S lam B hS hT U Y F hi hb h₀ k N
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have he := hb (-k) (barPath N)
    rw [neg_neg,barPath_barPath] at he
    rw [he,extend_bar,Function.comp_apply,barMap_apply]
    exact (h m hS hT (hi _ (neg_pos.mpr hk) _)).bar
  · subst k
    rw [h₀,extend_zero,Pi.zero_apply]
    exact SmoothTrace.zero _ _ _
  · exact h m hS hT (hi k hk N)

set_option maxHeartbeats 700000 in
theorem moving_uniform_bounds (M : ℕ) (E : ℝ) :
    ∃ d₀ : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, let Q := scaleQ L
      let d := d₀ m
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
  obtain ⟨d₀,hd⟩ := moving_uniform_trace w σ M E
  refine ⟨d₀,?_⟩
  filter_upwards [hd,moving_tiny_energy w σ M E,
    eventually_gt_atTop 0] with L htrace htiny hL
  intro m Q d s f S lam B hf hS hT U Y F hi hb h₀ k P H a i b c A N hp hH hN
  have hs : -(Q^2) ≤ s := by linarith only [(neg_le_abs s).trans hT.length]
  have hstart : s < -S := by linarith only [hT.start,hS]
  have hQ : 0 < Q := scaleQ_pos L
  have hpow := pow_nonneg hQ.le d
  obtain ⟨x,hx,hbound⟩ := htrace m hS hT hi hb h₀ k N
  refine ⟨x,hx,?_,?_⟩
  · have he := moving_start w σ hs hstart hL hQ hS hf hp hH b k (F k N)
    exact hbound.trans ((mul_le_mul_of_nonneg_left he hpow).trans_eq (mul_assoc _ _ _).symm)
  · intro hk
    have he := htiny hS hT hi hb h₀ hp hk hN
    rw [pow_add]
    exact hbound.trans ((mul_le_mul_of_nonneg_left he hpow).trans_eq (by simp only [mul_assoc]; rfl))

end GsqgSingular.WeightedStep
