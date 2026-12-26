/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepMovingBound

@[expose] public section

/-!
# Initial condition for every positive moving mode

The pencil and the two possible ending times are frozen before specifying
a clock trajectory. At most one positive response satisfies the resulting
initial condition. The selection on the low branch uses the actual
minimum-norm solution in the two Hilbert components.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (traceDegree)
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R s δ k L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (S : Schedule s 0 δ)
    (U : Graph (density φ) →L[ℝ] Graph (density φ)) (Y : Graph (density φ))

abbrev MotionWindow (L f D k : ℝ) :=
  Window (density φ) (α-1) R L (scaleMu L) f k (Real.sqrt (scaleQ L))⁻¹
    ((L^78)⁻¹) (-D) S U Y

def MovingInitial (L f D k : ℝ) (N X : Course ε M s) : Prop :=
  (7/2 < k → extend X s = 0) ∧
  (k ≤ 7/2 → ∃ v : MotionWindow (R := R) (α := α) S U Y L f D k, LowInitial w σ v N X)

variable {w σ S U Y} {N N' X X' : Course ε M s}

theorem MovingInitial.sub (h : MovingInitial w σ S U Y L f D k N X)
    (h' : MovingInitial w σ S U Y L f D k N' X') :
    MovingInitial w σ S U Y L f D k (N-N') (X-X') := by
  constructor
  · intro hk
    rw [extend_sub,Pi.sub_apply,h.1 hk,h'.1 hk,sub_zero]
  · intro hk
    obtain ⟨v,hv⟩ := h.2 hk
    obtain ⟨_,hv'⟩ := h'.2 hk
    exact ⟨v,low_initial_sub w σ v hv hv'⟩

theorem MovingInitial.same (h : MovingInitial w σ S U Y L f D k N X)
    (h' : MovingInitial w σ S U Y L f D k N X') : extend X s = extend X' s := by
  rcases lt_or_ge (7/2) k with hk|hk
  · rw [h.1 hk,h'.1 hk]
  obtain ⟨v,hv⟩ := h.2 hk
  obtain ⟨_,hv'⟩ := h'.2 hk
  unfold LowInitial at hv hv'
  exact w.embed_injective M (hv.trans hv'.symm)

theorem MovingInitial.odd (h : MovingInitial w σ S U Y L f D k N X)
    (hN : EvenPotential N) : OddGraph (w.embed M (extend X s)) := by
  rcases lt_or_ge (7/2) k with hk|hk
  · rw [h.1 hk,map_zero,oddGraph_iff σ w.bump.profile,map_zero]
    rfl
  obtain ⟨v,hv⟩ := h.2 hk
  exact low_initial_odd w σ v hv hN

theorem moving_sub (hs : s ≤ 0) {F : Course ε M s → Course ε M s}
    (he : ∀ N, IsResponse w S k N (F N))
    (hi : ∀ N, MovingInitial w σ S U Y L f D k N (F N))
    (N N' : Course ε M s) : F (N-N') = F N - F N' :=
  IsResponse.unique hs (he _) ((he N).sub (he N')) ((hi _).same ((hi N).sub (hi N')))

variable (w σ)

theorem clock_trace (m : ℕ) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s D f k : ℝ} {lam B : ℝ → ℝ},
      0 < D →
      ∀ hT : TimeChange.Evolution s (scaleQ L) D f E lam B,
      ∀ {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        (v : MotionWindow (R := R) (α := α) (clockSchedule hT (scaleQ_pos L)) U Y L f D k)
        {N : ℝ → FullGraph (density φ)} (hN : IntervalIntegrable N volume s 0),
      ∃ x : Jet (domain ε) m, w.embed m x = v.fullPath σ w.bump.profile hN s ∧
        ‖x‖ ≤ scaleQ L^(traceDegree α m ⌈E⌉₊) * ‖v.fullPath σ w.bump.profile hN s‖ := by
  filter_upwards [moving_trace w σ m ⌈E⌉₊] with L h
  intro s D f k lam B hD hT U Y v N hN
  have hlen : 0-s ≤ scaleQ L^2 := by
    rw [zero_sub]; exact (neg_le_abs s).trans hT.length
  exact h v hlen (clock_bound hT (scaleQ_ge_one L) hD.le) hN

theorem initial_trace (m : ℕ) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s D f k : ℝ} {lam B : ℝ → ℝ},
      0 < D →
      ∀ hT : TimeChange.Evolution s (scaleQ L) D f E lam B,
      ∀ {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        {N X : Course ε M s},
        MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) U Y L f D k N X →
        SmoothTrace w (scaleQ L^(traceDegree α m ⌈E⌉₊)) m (extend X s) := by
  filter_upwards [clock_trace w σ m E] with L h
  intro s D f k lam B hD hT U Y N X hi
  rcases lt_or_ge (7/2) k with hk | hk
  · rw [hi.1 hk]; exact SmoothTrace.zero _ _ _
  obtain ⟨v,hv⟩ := hi.2 hk
  unfold SmoothTrace
  unfold LowInitial at hv
  rw [hv]
  exact h hD hT v _

theorem initial_bound (E : ℝ) (M : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s D f k : ℝ} {lam B : ℝ → ℝ},
      0 < D →
      ∀ hT : TimeChange.Evolution s (scaleQ L) D f E lam B,
      ∀ {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        {N X : Course ε M s},
        MovingInitial w σ (clockSchedule hT (scaleQ_pos L)) U Y L f D k N X →
        ‖extend X s‖ ≤ scaleQ L^(traceDegree α M ⌈E⌉₊) * ‖w.embed M (extend X s)‖ := by
  filter_upwards [initial_trace (M := M) w σ M E] with L ht
  intro s D f k lam B hD hT U Y N X hi
  obtain ⟨x,hx,hb⟩ := ht hD hT hi
  rwa [w.embed_injective M hx] at hb

end GsqgSingular.WeightedStep
