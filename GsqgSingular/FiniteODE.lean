/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FiniteCut
public import GsqgSingular.GalerkinEnergy
public import GsqgSingular.RateReindex

@[expose] public section

/-!
# Global existence for each rectangular Galerkin equation

The cutoff is removed using the exact zeroth energy of the truncated
system. There is no assumption on the size of the initial coefficients
outside the selected finite box.
-/

noncomputable section
open Set
namespace GsqgSingular.Galerkin

namespace FiniteFlow

theorem norm_le_energy {N : ℕ} (x : State N) :
    ‖x‖ ≤ Real.sqrt (hsEnergy 0 (extend x)) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro k
  apply Real.le_sqrt_of_sq_le
  have h := ((extend_supported x).hs_summable 0).le_tsum k.val
    (fun j _ => by unfold hsWeight; positivity)
  simpa only [hsEnergy, hsWeight, pow_zero, one_mul, extend_mem] using h

theorem energy_conserved {α S : ℝ} {N : ℕ} {a : Orbit} {g : ℝ → ℝ}
    (hu : α ≤ 2) (hS : 0 < S)
    (hp : ∀ t ∈ Icc 0 S, Supported N (a t))
    (hs : ∀ t ∈ Icc 0 S, Synthesis.Symmetric (a t))
    (hd : ∀ t ∈ Icc 0 S, ∀ k : Mode, HasDerivWithinAt (fun r => a r k)
      ((g t : ℂ) * project N (rhs α (a t) (a t)) k) (Icc 0 S) t)
    {t : ℝ} (ht : t ∈ Icc 0 S) : hsEnergy 0 (a t) = hsEnergy 0 (a 0) := by
  refine const_on_slab hS (f := fun r => hsEnergy 0 (a r)) ?_ ht
  intro r hr
  have h := energy_scaled_deriv hp 0 hr (hd r hr)
  rwa [energyRate_zero hu (hp r hr).moments (hs r hr), mul_zero] at h

end FiniteFlow

open FiniteFlow

/-- At fixed cutoff the solution can be taken on any prescribed positive
closed time interval. Conjugate symmetry is imposed on the datum alone. -/
theorem truncated_exists_of_le {α S : ℝ} (hu : α ≤ 2) (hS : 0 < S) (N : ℕ)
    (a₀ : Coeff) (hs : Synthesis.Symmetric a₀) : ∃ a, Truncated α S N a₀ a := by
  let R := Real.sqrt (hsEnergy 0 (project N a₀)) + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨x, g, hg, hi, hsym, hd⟩ := scaled_exists hS hR α N a₀ hs
  let a : Orbit := fun t => extend (x t)
  have hp (t : ℝ) (_ht : t ∈ Icc 0 S) : Supported N (a t) := extend_supported _
  refine ⟨a, hi, hp, hsym, ?_⟩
  intro t ht k
  have he := energy_conserved (g := fun r => g (x r)) hu hS hp hsym hd ht
  have hnorm : ‖x t‖ ≤ R := by
    apply (norm_le_energy (x t)).trans
    change Real.sqrt (hsEnergy 0 (a t)) ≤ _
    rw [he, show a 0 = project N a₀ from hi]
    exact le_add_of_nonneg_right zero_le_one
  simpa only [hg _ hnorm, Complex.ofReal_one, one_mul] using hd t ht k

theorem truncated_exists {α S : ℝ} (_hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (N : ℕ) (a₀ : Coeff) (hs : Synthesis.Symmetric a₀) :
    ∃ a, Truncated α S N a₀ a :=
  truncated_exists_of_le hu hS N a₀ hs

/-- Every conjugate-symmetric Galerkin evolution has the same scalar energy
as its projected initial datum for the entire interval. -/
theorem Truncated.conserves_energy {α S : ℝ} {N : ℕ} {a₀ : Coeff} {a : Orbit}
    (h : Truncated α S N a₀ a) (hu : α ≤ 2) (hS : 0 < S)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    hsEnergy 0 (a t) = hsEnergy 0 (project N a₀) := by
  rw [← h.initial]
  refine energy_conserved (g := fun _ => 1) hu hS h.supported h.symm ?_ ht
  intro r hr k
  simpa only [Complex.ofReal_one, one_mul] using h.deriv r hr k

end GsqgSingular.Galerkin
