/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalIdentity
public import GsqgSingular.CrossDrift

@[expose] public section

/-! # Uniqueness against continuously differentiable scalar competitors -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.ClassicalSolution

open EnergyUnique
variable {α S t : ℝ} {f g : Field} {θ ψ : Path} {u v : Velocity}

theorem estimate (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (k : ClassicalSolution α g S ψ v) (ht : t ∈ Icc 0 S) :
    |∫ x in cell, density θ ψ u v t x| ≤
      (2 - α) * (wiener α (θ t)).toReal * energy (θ t) (ψ t) := by
  have hθ := Lifetime.slice h ht
  have hψ := k.slice ht
  have h₁ := (of_smooth h).velocity_slice ht
  have h₂ := k.velocity_slice ht
  have hl := Parseval.velocityLaw_sub hθ.1.continuous hψ.1.continuous h₁ h₂
    (h.law t ht) (k.law t ht)
  have he : Continuous (fun x => θ t x - ψ t x) := hθ.1.continuous.sub hψ.1.continuous
  have H := CrossDrift.drift_estimate ha hu he hθ (h₁.sub h₂) hl
  rw [ClassicalSolution.difference_identity (of_smooth h) k ht]
  simpa only [energy, Pi.sub_apply, map_sub, neg_sub] using H

theorem comparison (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (k : ClassicalSolution α g S ψ v) :
    energy (θ S) (ψ S) ≤ energy f g *
      Real.exp (∫ t in (0 : ℝ)..S, (2 - α) * (wiener α (θ t)).toReal) := by
  have hθ : UniformDecay.Regular S θ := ⟨h.positive,h.smooth,h.periodic⟩
  have hc : ContinuousOn (fun t => (2 - α) * (wiener α (θ t)).toReal) (Icc 0 S) :=
    continuousOn_const.mul (Wiener.continuousOn ha hu hθ)
  have H := Lifetime.gronwall h.positive.le ((of_smooth h).energy_continuous k) hc
    (fun t ht => ⟨_,(of_smooth h).energy_derivative k ht,
      (le_abs_self _).trans (estimate ha hu h k (Ioo_subset_Icc_self ht))⟩)
  simpa only [h.initial,k.initial] using H

theorem agrees (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (k : ClassicalSolution α f S ψ v) :
    EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S) := by
  have h' := of_smooth h
  have he : EqOn ψ θ (Icc 0 S) := by
    intro t ht
    rcases ht.1.eq_or_lt with hzero | hp
    · subst t
      exact k.initial.trans h.initial.symm
    have H := comparison ha hu (Lifetime.restrict h hp ht.2) (k.restrict hp ht.2)
    have hz : energy f f = 0 := by simp [energy]
    rw [hz, zero_mul] at H
    exact (ClassicalSolution.eq_of_energy_zero (h'.slice ht) (k.slice ht)
      (le_antisymm H (energy_nonneg _ _))).symm
  refine ⟨he,fun t ht => FourierUnique.velocity_unique (k.velocity_slice ht)
    (h'.velocity_slice ht) (k.velocityPeriodic t ht) (h.velocityPeriodic t ht) (k.law t ht) ?_⟩
  rw [he ht]
  exact h.law t ht

end GsqgSingular.ClassicalSolution

namespace GsqgSingular

theorem classical_uniqueness {α : ℝ} (ha : 1 < α) (hu : α ≤ 2) :
    ClassicalUniqueness α :=
  fun h k => ClassicalSolution.agrees ha hu h k

end GsqgSingular
