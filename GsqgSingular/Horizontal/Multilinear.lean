/- Jianuo Xu, 2026. CC BY 4.0.
   The frequency decomposition is adapted from Gsqg/SlowPush.lean,
   https://github.com/x-jn/gsqg-blowup, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   Here the measures may differ between inputs, and the weights act on
   the full compatible jet before taking the time supremum. -/
module

public import GsqgSingular.Horizontal.WeightedPush

@[expose] public section

/-!
# Multilinear estimates in the path norm

The input and output measures can be different. In particular a term
with one Lebesgue factor can be sent to Lebesgue measure even if the
other inputs have atoms. The case with only lattice inputs uses
`Push.first_frequency.map_sum_ac`.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet

/-- A single continuous frequency suffices to give an absolutely
continuous output. There is no assumption on the other slots beyond
σ-finiteness. -/
theorem sum_ac_of_volume {n : ℕ} {μ : Fin (n+1) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (i : Fin (n+1)) (hi : μ i = volume) :
    (Measure.pi μ).map (fun k => ∑ a, k a) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  have e := (measurePreserving_piFinSuccAbove μ i).symm
  let S := fun k : Fin (n+1) → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  rw [Measure.map_apply hS hs, ← e.map_eq, Measure.map_apply e.measurable (hS hs),
    Measure.prod_apply_symm (e.measurable (hS hs))]
  refine (lintegral_congr_ae (ae_of_all _ fun k => ?_)).trans lintegral_zero_fun
  have h := (quasiMeasurePreserving_add_right volume (∑ a, k a)).preimage_null hz
  have he (x : ℝ) : S ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
      (x,k)) = x + (∑ a, k a) := by
    unfold S
    rw [Fin.sum_univ_succAbove _ i]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [hi]
  change volume {x | S ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
      (x,k)) ∈ s} = 0
  simp only [he]
  exact h

theorem volume_sum_ac {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).map
      (fun k => ∑ a, k a) ≪ volume := by
  cases n with
  | zero => omega
  | succ n => exact sum_ac_of_volume (μ := fun _ => volume) 0 rfl

namespace Weights

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {W : Weights T} {U : ι → Weights T}

omit [CompactSpace T] in
/-- Every factor is evaluated at the same time before taking suprema. -/
theorem factor_sum_le (k : ι → ℝ) (t : T)
    (hρ : ∀ i, W.ρ t ≤ (U i).ρ t) (hw : (∏ i, (U i).w t) ≤ W.w t) :
    W.factor (∑ i, k i) t ≤ ∏ i, (U i).factor (k i) t := by
  simp only [factor, Finset.prod_div_distrib, ← Real.exp_sum]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (Finset.prod_pos fun i _ => (U i).w_pos t) hw
  apply Real.exp_monotone
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (W.ρ_nonneg t)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hρ i) (abs_nonneg _)

theorem envelope_tuple (k : ι → ℝ) (u : ι → C(T, Jet E m)) (v : C(T, Jet E m))
    (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t) (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, A (W.ω t) (∑ i, k i) (v t) ≤
      C * ∏ i, A ((U i).ω t) (k i) (u i t)) :
    W.envelope (∑ i, k i) v ≤ C * ∏ i, (U i).envelope (k i) (u i) := by
  refine W.envelope_le _ _ (mul_nonneg hC
    (Finset.prod_nonneg fun i _ => (U i).envelope_nonneg _ _)) fun t => ?_
  refine (mul_le_mul (factor_sum_le k t (hρ t) (hw t)) (hb t)
    (A_nonneg (W.ω_pos t).le _ _) (Finset.prod_nonneg fun i _ => (U i).factor_pos _ _ |>.le)).trans ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => mul_nonneg ((U i).factor_pos _ _).le
      (A_nonneg ((U i).ω_pos t).le _ _)) (fun i _ => (U i).le_envelope _ _ _)) hC

variable {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {ν : Measure ℝ} [SigmaFinite ν] {C : ℝ}
    {f : ι → ℝ → C(T, Jet E m)} {M : (ι → ℝ) → C(T, Jet E m)}

/-- Tuple paths are strongly measurable modulo the product measure, even
if each input has only been chosen up to its own null set. -/
theorem measurable_tuple {X : Type*} [NormedAddCommGroup X]
    {g : ι → ℝ → X} (hg : ∀ i, AEStronglyMeasurable (g i) (μ i)) :
    AEStronglyMeasurable (fun k : ι → ℝ => fun i => g i (k i)) (Measure.pi μ) := by
  classical
  let e := fun i : ι => fun x : X => fun j : ι => if i = j then x else 0
  have hc (i : ι) : Continuous (e i) := by
    apply continuous_pi
    intro j
    by_cases h : i = j <;> simp [e, h, continuous_id', continuous_const]
  have he (k : ι → ℝ) : (fun i => g i (k i)) = ∑ i, e i (g i (k i)) := by
    ext j
    simp [Finset.sum_apply, e]
  rw [funext he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (hc i).comp_aestronglyMeasurable ((hg i).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval μ i))

/-- The time-dependent n-linear estimate. Applied to a kernel with
constant C, the pushforward has exactly the same constant, independently
of the size of the frequency support and of the length of the interval. -/
theorem multilinear
    (hac : (Measure.pi μ).map (fun k => ∑ i, k i) ≪ ν)
    (hf : ∀ i, (U i).Finite (μ i) (f i)) (hM : AEStronglyMeasurable M (Measure.pi μ))
    (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t) (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) (hC : 0 ≤ C)
    (hb : ∀ᵐ k ∂Measure.pi μ, ∀ t, A (W.ω t) (∑ i, k i) (M k t) ≤
      C * ∏ i, A ((U i).ω t) (k i) (f i (k i) t)) :
    Integrable M (Measure.pi μ) ∧
      ∃ G : ℝ → C(T, Jet E m), W.Finite ν G ∧
        (∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
          (∫ k, φ (∑ i, k i) • M k ∂Measure.pi μ) = ∫ k, φ k • G k ∂ν) ∧
        (∀ᵐ k ∂ν, ENNReal.ofReal (W.envelope k (G k)) ≤
          density (Measure.pi μ) ν (fun k => ∑ i, k i)
            (fun l => C * ∏ i, (U i).envelope (l i) (f i (l i))) k) ∧
        W.mass ν G ≤ ENNReal.ofReal C * ∏ i, (U i).mass (μ i) (f i) := by
  let g := fun i k => (U i).envelope k (f i k)
  let B := fun k : ι → ℝ => C * ∏ i, g i (k i)
  have hg (i : ι) : Integrable (g i) (μ i) := (hf i).envelope
  have hi : Integrable B (Measure.pi μ) := (Integrable.fintype_prod hg).const_mul C
  have hs : Measurable (fun k : ι → ℝ => ∑ i, k i) := by fun_prop
  have he : ∀ᵐ k ∂Measure.pi μ, W.envelope (∑ i, k i) (M k) ≤ B k := by
    filter_upwards [hb] with k hk
    exact envelope_tuple k (fun i => f i (k i)) (M k) hρ hw hC hk
  obtain ⟨G, hG, ht, hd, hm⟩ := push hs hac hM hi he
  refine ⟨integrable_of_envelope_le hM hi he, G, hG, ht, hd, hm.trans_eq ?_⟩
  unfold B
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := μ) g,
    ENNReal.ofReal_mul hC, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun k => (U i).envelope_nonneg k (f i k))]
  exact congrArg (ENNReal.ofReal C * ·) (Finset.prod_congr rfl fun i _ => (hf i).mass_eq.symm)

end Weights
end GsqgSingular.Horizontal
