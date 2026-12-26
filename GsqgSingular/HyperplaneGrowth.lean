module

public import GsqgSingular.HyperplaneProjection

@[expose] public section

/-!
# Growth at an unstable frozen frequency

The sum of the projections stays bounded even near the collision. In the
unweighted estimate the small difference of exponentials is paired with
the possibly large single projection. This gives linear growth in time
in the limit of zero rate.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set GsqgSingular.Propagator

private theorem exp_gap {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp u - Real.exp (-u)| ≤ 2 * u * Real.exp u := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hu)))]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * u)) (Real.exp_pos u).le
  rw [← Real.exp_add, show -2 * u + u = -u by ring] at h
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quantitative data extracted from the two scalar eigenvectors. The
constant C controls the sum of the projections and the rate times their
difference. The individual projection bound D uses the asymmetric norm. -/
structure Unstable (J : Rotation (Pair E)) (κ : ℝ) (H : Pair E →L[ℝ] Pair E) (σ : ℝ)
    (g d : Pair E) (C D : ℝ) : Prop extends Eigenpair J κ H σ g d where
  freq : 0 < κ
  rate : 0 < σ
  base : 0 ≤ C
  cost : 0 ≤ D
  plus : ∀ x, ‖project J g d x‖ ≤ D * star κ x
  minus : ∀ x, ‖project J d g x‖ ≤ D * star κ x
  sum : ∀ x, ‖project J d g x + project J g d x‖ ≤ C * ‖x‖
  speed : ∀ x, σ * ‖project J g d x‖ ≤ C * ‖x‖
  central : ∀ {a t : ℝ} (hL : ContinuousOn (fun _ => generator J κ H) (Icc a t)),
    ∀ r ∈ Icc a t, ∀ s ∈ Icc r t, ∀ x, ‖flow hL r s (centre J g d x)‖ ≤ C * ‖x‖

namespace Unstable

variable {a t r s κ σ h C D : ℝ} {H : Pair E →L[ℝ] Pair E}
variable {J : Rotation (Pair E)} {g d : Pair E} (w : Unstable J κ H σ g d C D)
variable (hL : ContinuousOn (fun _ => generator J κ H) (Icc a t))
include w

theorem complement (hr : r ∈ Icc a t) (hs : s ∈ Icc r t) (x : Pair E) :
    ‖flow hL r s (x - project J g d x)‖ ≤ (C + D) * star κ x := by
  have he : Real.exp (-σ * (s - r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr w.rate.le) (sub_nonneg.mpr hs.1))
  rw [w.toEigenpair.flow_complement hr (Icc_subset_Icc_left hr.1 hs), add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((w.central hL r hr s hs x).trans (mul_le_mul_of_nonneg_left
      (norm_le_star w.freq x) w.base)) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (w.minus x)

/-- The backward branch is valid at equality of the two rates. -/
theorem split (hh : 0 ≤ h) (hle : h ≤ σ) : SplitGrowth hL (project J g d) κ h (C + D) := by
  have hp := add_nonneg w.base w.cost
  refine ⟨hp, ?_, ?_⟩
  · intro s hs r hr x
    exact (w.complement hL (Icc_subset_Icc_right hs.2 hr) ⟨hr.2, hs.2⟩ x).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp
        (Real.one_le_exp (mul_nonneg hh (sub_nonneg.mpr hr.2)))) (star_nonneg w.freq _))
  · intro s hs r hr x
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hle (sub_nonpos.mpr hr.1))
    rw [w.toEigenpair.flow_project (Icc_subset_Icc_left hs.1 hr) hs, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_right_comm (C + D), mul_comm]
    exact mul_le_mul ((w.plus x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left w.base)
        (star_nonneg w.freq _))) he (Real.exp_pos _).le
      (mul_nonneg hp (star_nonneg w.freq _))

/-- Forward evolution alone, exploiting the star bound for long waves. -/
theorem unsplit (hle : σ ≤ h) : SplitGrowth hL 0 κ h (C + 2 * D) := by
  have hc := w.base
  have hd := w.cost
  have hh := w.rate.le.trans hle
  refine ⟨by positivity, ?_, ?_⟩
  · intro s hs r hr x
    have hr' := Icc_subset_Icc_right hs.2 hr
    have hr₀ := sub_nonneg.mpr hr.2
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hr₀)
    have h₁ : flow hL r s x = flow hL r s (x - project J g d x) +
        Real.exp (σ * (s - r)) • project J g d x := by
      rw [← w.toEigenpair.flow_project (hL := hL) hr' hs, ← map_add, sub_add_cancel]
    rw [show (0 : Pair E →L[ℝ] Pair E) x = 0 from rfl, sub_zero, h₁,
      show C + 2 * D = C + D + D by ring, add_mul, add_mul (_ * _) (_ * _)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (w.complement hL hr' ⟨hr.2,hs.2⟩ x).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (add_nonneg hc hd)
          (Real.one_le_exp (mul_nonneg hh hr₀))) (star_nonneg w.freq _))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm D, mul_assoc]
      exact mul_le_mul he (w.plus x) (norm_nonneg _) (Real.exp_pos _).le
  · intro s _ r _ x
    rw [show (0 : Pair E →L[ℝ] Pair E) x = 0 from rfl, map_zero, norm_zero]
    exact mul_nonneg (by positivity) (star_nonneg w.freq x)

/-- At the collision the potentially large single projection is always
multiplied by a difference of exponentials. -/
theorem weak (hr : r ∈ Icc a t) (hs : s ∈ Icc r t) (x : Pair E) :
    ‖flow hL r s x‖ ≤ 2 * C * (1 + (s - r)) * Real.exp (σ * (s - r)) * ‖x‖ := by
  let u := σ * (s - r)
  have hr₀ := sub_nonneg.mpr hs.1
  have hu : 0 ≤ u := mul_nonneg w.rate.le hr₀
  have hc := w.base
  have hs' := Icc_subset_Icc_left hr.1 hs
  let p := project J g d x
  let q := project J d g x
  have heq : flow hL r s x = flow hL r s (centre J g d x) +
      Real.exp (-u) • (q + p) + (Real.exp u - Real.exp (-u)) • p := by
    rw [w.toEigenpair.flow_decomp hr hs', neg_mul, smul_add, sub_smul]
    unfold p q u
    abel
  have hp : ‖(Real.exp u - Real.exp (-u)) • p‖ ≤
      2 * (s - r) * Real.exp u * (C * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (exp_gap hu) (norm_nonneg p)).trans ?_
    calc
      _ = 2 * (s - r) * Real.exp u * (σ * ‖p‖) := by dsimp [u]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (w.speed x) (by positivity)
  have hd : ‖Real.exp (-u) • (q + p)‖ ≤ C * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))).trans (w.sum x)
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (w.central hL r hr s hs x) hd)) hp).trans ?_)
  have h := le_mul_of_one_le_right (mul_nonneg hc (norm_nonneg x)) (Real.one_le_exp hu)
  change _ ≤ 2 * C * (1 + (s - r)) * Real.exp u * ‖x‖
  linarith only [h]

theorem weak_exp (hle : σ ≤ h) (hr : r ∈ Icc a t) (hs : s ∈ Icc r t) (x : Pair E) :
    ‖flow hL r s x‖ ≤ 2 * C * (1 + (s - r)) * Real.exp (h * (s - r)) * ‖x‖ := by
  have h₀ := sub_nonneg.mpr hs.1
  have hc := w.base
  exact (w.weak hL hr hs x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle h₀))
      (by positivity)) (norm_nonneg _))

end Unstable

variable {h κ a t D : ℝ} {L : ℝ → Pair E →L[ℝ] Pair E}
variable {hL : ContinuousOn L (Icc a t)}

theorem SplitGrowth.zero (hκ : 0 < κ) (hD : 0 ≤ D)
    (hforward : ∀ s ∈ Icc a t, ∀ r ∈ Icc a s, ∀ x,
      ‖flow hL r s x‖ ≤ D * Real.exp (h * (s - r)) * ‖x‖) :
    SplitGrowth hL 0 κ h D := by
  refine ⟨hD, ?_, ?_⟩
  · intro s hs r hr x
    rw [show (0 : Pair E →L[ℝ] Pair E) x = 0 from rfl, sub_zero]
    exact (hforward s hs r hr x).trans (mul_le_mul_of_nonneg_left (norm_le_star hκ _) (by positivity))
  · intro s _ r _ x
    rw [show (0 : Pair E →L[ℝ] Pair E) x = 0 from rfl, map_zero, norm_zero]
    exact mul_nonneg (by positivity) (star_nonneg hκ x)

theorem Unstable.weak_unsplit {σ C : ℝ} {H : Pair E →L[ℝ] Pair E}
    {J : Rotation (Pair E)} {g d : Pair E} (w : Unstable J κ H σ g d C D)
    (hL : ContinuousOn (fun _ => generator J κ H) (Icc a t))
    (hat : a ≤ t) (hle : σ ≤ h) : SplitGrowth hL 0 κ h (2 * C * (1 + (t - a))) := by
  have hc := w.base
  have h₀ := sub_nonneg.mpr hat
  refine SplitGrowth.zero w.freq (by positivity) ?_
  intro s hs r hr x
  refine (w.weak_exp hL hle (Icc_subset_Icc_right hs.2 hr) ⟨hr.2,hs.2⟩ x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sub_le_sub hs.2 hr.1))
      (by positivity)) (Real.exp_pos _).le) (norm_nonneg _)

end GsqgSingular.Hyperplane
