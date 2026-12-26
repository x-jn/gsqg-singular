/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Lift

@[expose] public section

/-!
# Comparison of multilinear operators

A difference estimate on the clock-dependent jets gives the corresponding
estimate on the actual pushed-forward coefficient classes. The chosen
representatives can be unrelated to one another on their respective
exceptional sets.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Weights
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Set ℝ} [CompactSpace E]
    {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {ν : Measure ℝ} [SigmaFinite ν] {U : ι → Weights T} {W : Weights T}

omit [SigmaFinite ν] in
theorem integral_envelope (u : W.Space ν E m) :
    (∫ k, W.envelope k (coeff u k) ∂ν) = ‖u‖ := by
  have he := (finite_coeff u).mass_eq
  rw [mass_coeff] at he
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => W.envelope_nonneg _ _) (norm_nonneg _)).mp he.symm

/-- A bound in total order before frequency addition suffices. -/
theorem norm_tuple_difference
    (hac : (Measure.pi μ).map (fun k => ∑ i, k i) ≪ ν)
    (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t) (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)
    {C : ℝ} (hC : 0 ≤ C) (u : ∀ i, (U i).Space (μ i) E m)
    {M N : (ι → ℝ) → C(T, Jet E m)} {x y : W.Space ν E m}
    (hM : Integrable M (Measure.pi μ)) (hN : Integrable N (Measure.pi μ))
    (hx : Tests (Measure.pi μ) (fun k => ∑ i, k i) M ν (coeff x))
    (hy : Tests (Measure.pi μ) (fun k => ∑ i, k i) N ν (coeff y))
    (hb : ∀ᵐ k ∂Measure.pi μ, ∀ t, A (W.ω t) (∑ i, k i) (M k t - N k t) ≤
      C * ∏ i, A ((U i).ω t) (k i) (coeff (u i) (k i) t)) :
    ‖x-y‖ ≤ C * ∏ i, ‖u i‖ := by
  let g := fun i k => (U i).envelope k (coeff (u i) k)
  let B := fun k : ι → ℝ => C * ∏ i, g i (k i)
  have hg (i : ι) : Integrable (g i) (μ i) := (finite_coeff (u i)).envelope
  have hi : Integrable B (Measure.pi μ) := (Integrable.fintype_prod hg).const_mul C
  have hs : Measurable (fun k : ι → ℝ => ∑ i, k i) := by fun_prop
  have he : ∀ᵐ k ∂Measure.pi μ, W.envelope (∑ i, k i) (M k - N k) ≤ B k := by
    filter_upwards [hb] with k hk
    exact envelope_tuple k (inputs u k) _ hρ hw hC hk
  refine (norm_sub_le_of_push hs hac hM hN hx hy hi he).trans_eq ?_
  unfold B
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := μ) g]
  exact congrArg (C * ·) (Finset.prod_congr rfl fun i _ => integral_envelope (u i))

end GsqgSingular.Horizontal.Weights
