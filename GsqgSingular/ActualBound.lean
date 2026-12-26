module

public import GsqgSingular.ActualEnergy
public import GsqgSingular.RateSum

@[expose] public section

/-! # The Sobolev estimate with the singular continuation functional -/
noncomputable section
open Set
namespace GsqgSingular
open Galerkin
variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem Solves.hs_rate (h : Solves α f S θ u) (hα : 1 < α) (hu : α ≤ 2)
    (m : ℕ) (ht : t ∈ Icc 0 S) :
    |energyRate α m (fourier (θ t))| ≤
      4^m * (wiener α (θ t)).toReal * hsEnergy m (fourier (θ t)) := by
  have hf := Lifetime.slice h ht
  rw [← Wiener.tsum_eq hα hu hf]
  exact abs_energyRate_le hα hu m (Synthesis.moments hf) (Synthesis.fourier_symmetric _)

theorem energyEstimate (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) :
    Lifetime.EnergyEstimate α (fun f => hsEnergy m (fourier f)) := by
  refine ⟨4^m, by positivity, ?_⟩
  intro f S θ u h
  refine ⟨tsum_nonneg (fun k => by unfold hsWeight; positivity), h.hs_continuous m, ?_⟩
  intro t ht
  have he := Ioo_subset_Icc_self ht
  exact ⟨_, (h.hs_derivative m he).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    (le_abs_self _).trans (h.hs_rate hα hu m he)⟩

end GsqgSingular
