/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyPhysical
public import GsqgSingular.GlobalEnergyRecovery

@[expose] public section

/-!
# The two normalised Sobolev errors for a comparison

The initial mismatch is measured at width w. Each residual is
measured at its own physical width, even at the closed endpoints.
-/

noncomputable section
open Set
namespace GsqgSingular.BareTangent

open Scales FrameChain LayerScale
open RecoveryEnergy (Division span)
open GlobalEnergy (FinReg small_size)

variable {α b first c C c' C' S m β : ℝ} {n i : ℕ}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {P : Division}

theorem normalized_errors (hb : 40 ≤ b) (hC : C'+2 ≤ b) (hm : 2 ≤ m)
    (hg : Growth b c' C' n (lengths y)) (hi : i ≤ n) (hS : S ≤ T b)
    (hr : P.regular S) (h : P.bounds m β z y i) :
    let M := Q b (i+1)^m
    GlobalEnergy.size (w b i) ((Schauder.profile z (i+1)).val - P.G 0 0) ≤ Real.exp (-40*M) ∧
    ∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l),
      GlobalEnergy.size (span y first (t+P.τ l) (i+1)) (P.r l t) ≤ Real.exp (-40*M) := by
  intro M
  have hM : 256 ≤ M := GlobalEnergy.large_budget hb hm _
  have hcost (t : ℝ) (ht : t ∈ Icc 0 (T b)) :
      (span y first t (i+1))⁻¹ ≤ Real.exp M := RecoveryEnergy.width_cost hb hC hm hg hi ht
  constructor
  · have hcost₀ := hcost 0 (left_mem_Icc.mpr (T_pos b).le)
    rw [span, hg.initial_width hi] at hcost₀
    have hl := Nat.succ_pos P.N
    have hs : 0 ∈ Icc 0 (P.ℓ 0) := left_mem_Icc.mpr (hr.1.2.2.2 0 hl).1.le
    have hG := (hr.2.1 0 hl).1 0 hs
    exact small_size (w_pos b i) hM hcost₀
      ((FinReg.of_smooth (Schauder.profile z (i+1)).regular 6).sub
        (hG.mono (by decide))) h.2.1
  · intro l hl t ht
    have hs := Icc_subset_Icc_right hS (hr.1.mem hl ht)
    exact small_size ((y i).F.δ_pos (w_pos b i) hs) hM (hcost _ hs)
      (hr.2.2.2.1 l hl t ht) (h.2.2 l hl t ht)

end GsqgSingular.BareTangent
