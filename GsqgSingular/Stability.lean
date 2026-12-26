module

public import GsqgSingular.DriftSum
public import GsqgSingular.Interaction
public import GsqgSingular.Symbol
public import GsqgSingular.Wiener

@[expose] public section

/-!
# Singular gSQG stability in physical L²

For a smooth reference solution θ the cost of comparison is the integral
of its Wiener seminorm of order α, with coefficient 2−α. In particular
the growth coefficient vanishes at the stationary endpoint. The proof
retains the two components of the actual periodic velocity throughout.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Real

namespace GsqgSingular.Stability
open EnergyUnique

variable {α S t : ℝ} {f g e W : Field} {θ ψ : Path} {u v : Velocity}

/-- Identification of the double sum with a physical integral, by taking the
zero Fourier coefficient of the product. -/
theorem form_hasSum (hu : α ≤ 2) (he : SmoothPeriodic e) (hW : SmoothPeriodic W)
    {V : Point → Point} (hv : ContDiff ℝ ∞ V) (hp : Periodic V) (hl : VelocityLaw α e V) :
    HasSum (DriftSum.term α (fourier e) (fourier W))
      (mean (fun x => e x * -(fderiv ℝ W x (V x))) : ℂ) := by
  let T : Field := fun x => -(fderiv ℝ W x (V x))
  have hc : Continuous T := ((hW.1.continuous_fderiv (by simp)).clm_apply hv.continuous).neg
  have h₀ := Interaction.product_hasSum he hc 0
  simp only [FourierUnique.fourier_zero, zero_sub] at h₀
  have h := (DriftSum.summable hu he hW).hasSum
  have ht : HasSum (fun k => fourier e k * fourier T (-k))
      (∑' x, DriftSum.term α (fourier e) (fourier W) x) :=
    h.prod_fiberwise (fun k =>
      (Interaction.transport_hasSum hW hv hp hl (-k)).mul_left (fourier e k))
  exact (ht.unique h₀) ▸ h

/-- The derivative on the error cancels inside the integral.
Both sides use unnormalized area on the cell. -/
theorem drift_estimate (hα : 1 < α) (hu : α ≤ 2) (he : SmoothPeriodic e)
    (hW : SmoothPeriodic W) {V : Point → Point} (hv : ContDiff ℝ ∞ V)
    (hp : Periodic V) (hl : VelocityLaw α e V) :
    |∫ x in cell, 2 * e x * -(fderiv ℝ W x (V x))| ≤
      (2 - α) * (wiener α W).toReal * ∫ x in cell, e x ^ 2 := by
  have h := DriftSum.paired (sub_nonneg.mpr hu) (abs_drift_le hα hu)
    (Parseval.parseval he.1.continuous) (Wiener.hasSum hα hu hW)
    (form_hasSum hu he hW hv hp hl)
  let c := ((2 * π) ^ 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← two_mul] at h
  simp only [mean] at h
  simp_rw [mul_assoc (2 : ℝ) (e _)]
  rw [integral_const_mul]
  apply le_of_mul_le_mul_left _ hc
  rw [show ∀ u : ℝ, c * |u| = |c * u| from fun u => by rw [abs_mul, abs_of_pos hc]]
  convert h using 1
  · congr 1
    unfold c
    ring
  · unfold c
    ring

/-- Differential inequality for two genuine solutions on a common closed
interval. Only the first scalar occurs in the growth coefficient. -/
theorem differential_inequality (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (k : Solves α g S ψ v) (ht : t ∈ Icc 0 S) :
    |∫ x in cell, density θ ψ u v t x| ≤
      (2 - α) * (wiener α (θ t)).toReal * energy (θ t) (ψ t) := by
  have hθ := Lifetime.slice h ht
  have hψ := Lifetime.slice k ht
  have h₁ : ContDiff ℝ ∞ (u t) := h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have h₂ : ContDiff ℝ ∞ (v t) := k.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have he : SmoothPeriodic (fun x => θ t x - ψ t x) := ⟨hθ.1.sub hψ.1,
    fun x p => congrArg₂ (· - ·) (hθ.2 x p) (hψ.2 x p)⟩
  have hp : Periodic (fun x => u t x - v t x) :=
    fun x p => congrArg₂ (· - ·) (h.velocityPeriodic t ht x p) (k.velocityPeriodic t ht x p)
  have hl := Parseval.velocityLaw_sub hθ.1.continuous hψ.1.continuous h₁.continuous
    h₂.continuous (h.law t ht) (k.law t ht)
  have H := drift_estimate hα hu he hθ (h₁.sub h₂) hp hl
  rw [difference_identity h k ht]
  simpa only [energy, map_sub, neg_sub] using H

/-- Stability at the right endpoint, with the integrated Wiener cost.
This holds on every shorter closed interval by restriction. -/
theorem comparison (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (k : Solves α g S ψ v) :
    energy (θ S) (ψ S) ≤ energy f g *
      Real.exp (∫ t in (0 : ℝ)..S, (2 - α) * (wiener α (θ t)).toReal) := by
  have hθ : UniformDecay.Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have hc : ContinuousOn (fun t => (2 - α) * (wiener α (θ t)).toReal) (Icc 0 S) :=
    continuousOn_const.mul (Wiener.continuousOn hα hu hθ)
  have H := Lifetime.gronwall h.positive.le (energy_continuous h k) hc
    (fun t ht => ⟨_, energy_derivative h k ht, (le_abs_self _).trans
      (differential_inequality hα hu h k (Ioo_subset_Icc_self ht))⟩)
  simpa only [h.initial, k.initial] using H

/-- Closed-solution uniqueness, including both time faces and both fields. -/
theorem unique_closed (hα : 1 < α) (hu : α ≤ 2) : Lifetime.UniqueClosed α := by
  intro f S θ ψ u v h k
  have he : EqOn θ ψ (Icc 0 S) := by
    intro t ht
    rcases ht.1.eq_or_lt with ht0 | ht0
    · subst t
      exact h.initial.trans k.initial.symm
    · have H := comparison hα hu (Lifetime.restrict h ht0 ht.2) (Lifetime.restrict k ht0 ht.2)
      have hz : energy f f = 0 := by simp [energy]
      rw [hz, zero_mul] at H
      exact eq_of_energy_zero (Lifetime.slice h ht) (Lifetime.slice k ht)
        (le_antisymm H (energy_nonneg _ _))
  exact ⟨he, fun _ ht => FourierUnique.velocity_slice_unique h k ht ht (he ht)⟩

end GsqgSingular.Stability
