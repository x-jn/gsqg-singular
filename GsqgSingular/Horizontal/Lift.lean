/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Multilinear
public import GsqgSingular.Horizontal.Stability
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

/-!
# Multilinear operators on the complete path spaces

A coefficient kernel is evaluated at the tuple of input frequencies
before summation. The lifted operator is a genuine bounded multilinear
map, so it can be used both in convergent diagonal power series and
in estimates with distinguished arguments.
-/

noncomputable section
open Set MeasureTheory Function
open scoped ENNReal
namespace GsqgSingular.Horizontal.Weights
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {W : Weights T} {ν : Measure ℝ} {C : ℝ}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
private theorem lift_of_tests {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {S : Ω → ℝ} (hS : Measurable S) (hC : 0 ≤ C)
    (M : (∀ i, X i) → Ω → C(T, Jet E m))
    (hi : ∀ u, Integrable (M u) p)
    (ht : ∀ u, ∃ g : W.Space ν E m, Tests p S (M u) ν (coeff g) ∧
      ‖g‖ ≤ C * ∏ i, ‖u i‖)
    (hadd : ∀ [DecidableEq ι] u i (x y : X i), M (update u i (x+y)) =ᵐ[p]
      M (update u i x) + M (update u i y))
    (hsmul : ∀ [DecidableEq ι] u i (c : ℂ) (x : X i), M (update u i (c • x)) =ᵐ[p]
      c • M (update u i x)) :
    ∃ D : ContinuousMultilinearMap ℂ X (W.Space ν E m), ‖D‖ ≤ C ∧
      ∀ u, Integrable (M u) p ∧ Tests p S (M u) ν (coeff (D u)) := by
  choose d hd hn using ht
  have he (u : ∀ i, X i) (g : W.Space ν E m)
      (h : Tests p S (M u) ν (coeff g)) : d u = g :=
    eq_of_coeff_ae ((hd u).unique h (finite_coeff _).integrable (finite_coeff _).integrable)
  let L : (Π i, X i) →ₘₗ[ℂ] W.Space ν E m :=
    { toFun := d
      map_update_add' := by
        intro _ u i x y
        apply he
        exact (((hd _).add hS (hd _) (hi _) (hi _) (finite_coeff _).integrable
          (finite_coeff _).integrable).congr_input (hadd u i x y).symm).congr
            (coeff_add _ _).symm
      map_update_smul' := by
        intro _ u i c x
        apply he
        exact (((hd _).smul c).congr_input (hsmul u i c x).symm).congr
          (coeff_smul _ _).symm }
  exact ⟨L.mkContinuous C hn, L.mkContinuous_norm_le hC hn, fun u => ⟨hi u, hd u⟩⟩

variable {μ : ι → Measure ℝ} {U : ι → Weights T}

/-- The tuple of coefficient paths before summation. -/
def inputs (u : ∀ i, (U i).Space (μ i) E m) (k : ι → ℝ) (i : ι) :
    C(T, Jet E m) := coeff (u i) (k i)

omit [Fintype ι] in
theorem inputs_update [DecidableEq ι] (u : ∀ i, (U i).Space (μ i) E m)
    (i : ι) (x : (U i).Space (μ i) E m) (k : ι → ℝ) :
    inputs (update u i x) k = update (inputs u k) i (coeff x (k i)) := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [inputs]
  · simp [inputs, ha]

variable [∀ i, SigmaFinite (μ i)] [SigmaFinite ν]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- A continuous family of multilinear kernels with the uniform
pointwise total-order bound gives the corresponding operator with
exactly that bound. Each input may carry its own time weight, radius
and frequency measure. -/
theorem lift_kernel
    (hac : (Measure.pi μ).map (fun k => ∑ i, k i) ≪ ν)
    (K : (ι → ℝ) → MultilinearMap (RingHom.id ℂ)
      (fun _ : ι => C(T, Jet E m)) C(T, Jet E m))
    (hK : Continuous (fun z : (ι → ℝ) × (ι → C(T, Jet E m)) => K z.1 z.2))
    (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t) (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)
    (hC : 0 ≤ C)
    (hb : ∀ k u t, A (W.ω t) (∑ i, k i) (K k u t) ≤
      C * ∏ i, A ((U i).ω t) (k i) (u i t)) :
    ∃ D : ContinuousMultilinearMap ℂ (fun i => (U i).Space (μ i) E m) (W.Space ν E m),
      ‖D‖ ≤ C ∧ ∀ u, Integrable (fun k => K k (inputs u k)) (Measure.pi μ) ∧
        Tests (Measure.pi μ) (fun k => ∑ i, k i)
        (fun k => K k (inputs u k)) ν (coeff (D u)) := by
  let M := fun (u : ∀ i, (U i).Space (μ i) E m) (k : ι → ℝ) => K k (inputs u k)
  have hs : Measurable (fun k : ι → ℝ => ∑ i, k i) := by fun_prop
  have hm (u : ∀ i, (U i).Space (μ i) E m) : AEStronglyMeasurable (M u) (Measure.pi μ) :=
    hK.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
      (measurable_tuple (μ := μ) (fun i => (finite_coeff (u i)).measurable)))
  have h (u : ∀ i, (U i).Space (μ i) E m) :=
    multilinear hac (fun i => finite_coeff (u i)) (hm u) hρ hw hC
      (ae_of_all _ fun k => hb k (inputs u k))
  refine lift_of_tests hs hC M (fun u => (h u).1) ?_ ?_ ?_
  · intro u
    obtain ⟨g,hg,ht,_,hn⟩ := (h u).2
    refine ⟨hg.toSpace, Tests.congr ht (coeff_toSpace hg).symm, ?_⟩
    simp only [mass_coeff, ← norm_toSpace hg, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => norm_nonneg (u i)), ← ENNReal.ofReal_mul hC] at hn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn
  · intro _ u i x y
    filter_upwards [(Measure.quasiMeasurePreserving_eval μ i).ae (coeff_add x y)] with k hk
    change coeff (x + y) (k i) = coeff x (k i) + coeff y (k i) at hk
    simp only [M, inputs_update, hk, MultilinearMap.map_update_add, Pi.add_apply]
  · intro _ u i c x
    filter_upwards [(Measure.quasiMeasurePreserving_eval μ i).ae (coeff_smul c x)] with k hk
    change coeff (c • x) (k i) = c • coeff x (k i) at hk
    simp only [M, inputs_update, hk, MultilinearMap.map_update_smul, Pi.smul_apply,
      RingHom.id_apply]

end GsqgSingular.Horizontal.Weights
