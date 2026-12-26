/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWorkGlue
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.Horizontal.LatticeConvergence

@[expose] public section

/-!
# Continuity of a family sampled from a common coefficient surface

An identity of physical values at each parameter and time implies
the corresponding identity of all Fourier coefficients. Summability
on the common surface then gives continuity in the norm with a sum
over frequencies outside the time supremum.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Set
open LateIteration (Tracked pad clamp uniform Common)
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 880000

variable {S T X : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace X]
    {W : Weights S} {W' : Weights T} {G : Grid} {m : ℕ} {K J ε : ℝ}

theorem work_coeff_at (U : Work G K W ε m) (V : Work G J W' ε m)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (t : S) (s : T)
    (h : ∀ x y, workValue U x t y = workValue V x s y) (n : ℤ) :
    coeff U n t = coeff V n s := by
  have he (x : ℝ) : synth G (ENNReal.ofReal K) W (domain ε) m x t U =
      synth G (ENNReal.ofReal J) W' (domain ε) m x s V := by
    obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
    apply coord_zero_injective _ m hl hd
    exact ContinuousMap.ext (h x)
  rw [inversion U,inversion V]
  simp only [he]

variable {I : Set ℝ} [CompactSpace I] {Q : X → Moving}

theorem tracked_of_surface (V : Work G K (uniform S) ε m)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (U : ∀ a, (Q a).Paths G K (domain ε) m)
    (f : X × I → S) (hf : Continuous f)
    (hv : ∀ (a : X) (t : I) x y, workValue (U a) x (clamp I (Q a) t) y =
      workValue V x (f (a,t)) y) : Tracked I U := by
  have he (a : X) (n : ℤ) (t : I) : coeff (pad I (U a)) n t = coeff V n (f (a,t)) := by
    rw [LateIteration.pad_coeff]
    exact work_coeff_at (U a) V h₀ hε _ _ (hv a t) n
  have hc (n : ℤ) : Continuous fun a => coeff (pad I (U a)) n := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((coeff V n).continuous.comp hf).congr fun z => (he z.1 n z.2).symm
  let g := fun n a => place G 0 (uniform I) n (coeff (pad I (U a)) n)
  have hcont (n) : Continuous (g n) := (place_continuous G 0 (uniform I) n).comp (hc n)
  have hb (n) (a) : ‖g n a‖ ≤ weight (uniform S) (ENNReal.ofReal K) (G.freq n) (coeff V n) := by
    unfold g
    rw [norm_place]
    refine Weights.envelope_le _ _ _ (weight_nonneg ..) fun t => ?_
    have ht := (atFreq (uniform S) (ENNReal.ofReal K) (G.freq n)).le_envelope
      (G.freq n) (coeff V n) (f (a,t))
    rw [factor_eq,he]
    rw [factor_eq] at ht
    change Real.exp (0 * height 0 (G.freq n)) / 1 *
      A 1 (G.freq n) (coeff V n (f (a,t))) ≤ _
    change Real.exp (0 * height (ENNReal.ofReal K) (G.freq n)) / 1 *
      A 1 (G.freq n) (coeff V n (f (a,t))) ≤ _ at ht
    rw [zero_mul] at ht ⊢
    exact ht
  exact (continuous_tsum hcont (hasSum_weight V).summable hb).congr fun a =>
    (hasSum_place (pad I (U a))).tsum_eq

end GsqgSingular.PacketBudget
