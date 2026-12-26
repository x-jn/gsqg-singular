module

public import GsqgSingular.PropagatorWeighted

@[expose] public section

/-! # The two analytic radii in ev:weights and ev:thin

Here f is λ_f, P is the additional divisor P_* of ev:thin, and S and T
are the lengths of the late interval and the first strip respectively.
The usual radius is recovered at P = 1. The loss in ev:absorb is explicit
and independent of the frequency, including on an arbitrary subinterval.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory

variable {f P Q S T s t u k Λ : ℝ} {lam : ℝ → ℝ}

def baseRadius (f P : ℝ) := f / (16 * P)
def rate (f P S : ℝ) := baseRadius f P / (4 * S)
def firstRate (f P T : ℝ) := baseRadius f P / (2 * T)

/-- Continuous joining of the two slopes at sₑ = -S. -/
def movingRadius (f P Q S t : ℝ) :=
  baseRadius f P - rate f P (Q^2) * (min t (-S) + Q^2) -
    rate f P S * (max t (-S) + S)

/-- Radius of the periodic first strip on [-T,0]. -/
def firstRadius (f P T t : ℝ) := baseRadius f P - firstRate f P T * (t + T)

theorem firstRadius_eq (f P T t : ℝ) :
    firstRadius f P T t = baseRadius f P * (1 - (t+T) / (2*T)) := by
  unfold firstRadius firstRate
  ring

theorem rate_pos (hf : 0 < f) (hp : 0 < P) (hS : 0 < S) : 0 < rate f P S := by
  unfold rate baseRadius
  positivity

theorem firstRate_pos (hf : 0 < f) (hp : 0 < P) (hT : 0 < T) : 0 < firstRate f P T := by
  unfold firstRate baseRadius
  positivity

theorem inv_rate (hf : 0 < f) (hp : 0 < P) (hS : 0 < S) :
    1 / rate f P S = 64 * P * S / f := by
  unfold rate baseRadius
  field_simp
  ring

theorem inv_firstRate (hf : 0 < f) (hp : 0 < P) (hT : 0 < T) :
    1 / firstRate f P T = 32 * P * T / f := by
  unfold firstRate baseRadius
  field_simp
  ring

theorem movingRadius_continuous (f P Q S : ℝ) : Continuous (movingRadius f P Q S) := by
  unfold movingRadius
  fun_prop

theorem firstRadius_continuous (f P T : ℝ) : Continuous (firstRadius f P T) := by
  unfold firstRadius
  fun_prop

theorem movingRadius_antitone (hf : 0 < f) (hp : 0 < P) (hQ : 0 < Q) (hS : 0 < S) :
    Antitone (movingRadius f P Q S) := by
  intro u t h
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (min_le_min_right _ h) _) (rate_pos hf hp (sq_pos_of_pos hQ)).le) _)
    (mul_le_mul_of_nonneg_left (add_le_add_left (max_le_max_right _ h) _)
      (rate_pos hf hp hS).le)

theorem movingRadius_early (f P Q : ℝ) (hu : u ≤ t) (ht : t ≤ -S) :
    movingRadius f P Q S u - movingRadius f P Q S t = rate f P (Q^2) * (t-u) := by
  simp only [movingRadius, min_eq_left (hu.trans ht), max_eq_right (hu.trans ht),
    min_eq_left ht, max_eq_right ht]
  ring

theorem movingRadius_late (f P Q : ℝ) (hu : -S ≤ u) (ht : u ≤ t) :
    movingRadius f P Q S u - movingRadius f P Q S t = rate f P S * (t-u) := by
  simp only [movingRadius, min_eq_right hu, max_eq_left hu, min_eq_right (hu.trans ht),
    max_eq_left (hu.trans ht)]
  ring

theorem firstRadius_diff (f P T u t : ℝ) :
    firstRadius f P T u - firstRadius f P T t = firstRate f P T * (t-u) := by
  unfold firstRadius
  ring

theorem movingRadius_bounds (hf : 0 < f) (hp : 0 < P) (hQ : 0 < Q) (hS : 0 < S)
    (he : -(Q^2) ≤ -S) (ht : t ∈ Icc (-(Q^2)) 0) :
    baseRadius f P / 2 ≤ movingRadius f P Q S t ∧ movingRadius f P Q S t ≤ baseRadius f P := by
  have hd := movingRadius_antitone hf hp hQ hS
  have hz : movingRadius f P Q S (-(Q^2)) = baseRadius f P := by
    simp only [movingRadius,min_eq_left he,max_eq_right he,neg_add_cancel,mul_zero,sub_zero]
  have h₁ := movingRadius_early f P Q he le_rfl
  have h₂ := movingRadius_late f P Q le_rfl (neg_nonpos.mpr hS.le)
  have h₃ : rate f P (Q^2) * Q^2 = baseRadius f P / 4 := by
    unfold rate
    field_simp
  have h₄ : rate f P S * S = baseRadius f P / 4 := by
    unfold rate
    field_simp
  refine ⟨le_trans ?_ (hd ht.2),(hd ht.1).trans_eq hz⟩
  linarith only [hz,h₁,h₂,h₃,h₄,mul_nonneg (rate_pos hf hp (sq_pos_of_pos hQ)).le hS.le]

theorem firstRadius_bounds (hf : 0 < f) (hp : 0 < P) (hT : 0 < T)
    (ht : t ∈ Icc (-T) 0) :
    baseRadius f P / 2 ≤ firstRadius f P T t ∧ firstRadius f P T t ≤ baseRadius f P := by
  have hc : firstRate f P T * T = baseRadius f P / 2 := by
    unfold firstRate
    field_simp
  have h := firstRate_pos hf hp hT
  unfold firstRadius
  constructor
  · linarith only [hc,mul_nonpos_of_nonneg_of_nonpos h.le ht.2]
  · exact sub_le_self _ (mul_nonneg h.le (neg_le_iff_add_nonneg.mp ht.1))

/-- The early integral can be evaluated with the radius at a later
observation time, including after the joining point. -/
theorem ev_absorb_early (hf : 0 < f) (hp : 0 < P) (hQ : 0 < Q) (hS : 0 < S)
    (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (hut : u ≤ t) (he : t ≤ -S) (hts : t ≤ s)
    (hl : ContinuousOn lam (Icc u t)) (hb : ∀ r ∈ Icc u t, lam r ≤ Λ) :
    (∫ r in u..t, lam r * k * Real.exp
      (-(movingRadius f P Q S r - movingRadius f P Q S s) * k)) ≤ Λ * (64 * P * Q^2 / f) := by
  rw [← inv_rate hf hp (sq_pos_of_pos hQ)]
  refine ev_absorb hut hk (rate_pos hf hp (sq_pos_of_pos hQ)) hΛ hl
    (movingRadius_continuous f P Q S).continuousOn hb ?_
  intro r hr
  rw [← movingRadius_early f P Q hr.2 he]
  exact sub_le_sub_left (movingRadius_antitone hf hp hQ hS hts) _

/-- Moving strips lose at most 128 P S in ev:absorb. -/
theorem ev_absorb_late (hf : 0 < f) (hp : 0 < P) (Q : ℝ) (hS : 0 < S)
    (hk : 0 ≤ k) (hu : -S ≤ u) (hut : u ≤ t)
    (hl : ContinuousOn lam (Icc u t)) (hb : ∀ r ∈ Icc u t, lam r ≤ 2 * f) :
    (∫ r in u..t, lam r * k * Real.exp
      (-(movingRadius f P Q S r - movingRadius f P Q S t) * k)) ≤ 128 * P * S := by
  refine (ev_absorb hut hk (rate_pos hf hp hS) (by positivity : 0 ≤ 2*f) hl
    (movingRadius_continuous f P Q S).continuousOn hb
    (fun _ hr => (movingRadius_late f P Q (hu.trans hr.1) hr.2).ge)).trans_eq ?_
  rw [inv_rate hf hp hS]
  field_simp
  ring

/-- The first strip loses at most 32 P T. -/
theorem ev_absorb_first (hf : 0 < f) (hp : 0 < P) (hT : 0 < T)
    (hk : 0 ≤ k) (hut : u ≤ t) :
    (∫ r in u..t, f * k * Real.exp
      (-(firstRadius f P T r - firstRadius f P T t) * k)) ≤ 32 * P * T := by
  refine (ev_absorb hut hk (firstRate_pos hf hp hT) hf.le
    (continuousOn_const (c := f)) (firstRadius_continuous f P T).continuousOn
    (fun _ _ => le_rfl) (fun _ _ => (firstRadius_diff f P T _ _).ge)).trans_eq ?_
  rw [inv_firstRate hf hp hT]
  field_simp

end GsqgSingular.Propagator
