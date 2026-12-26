/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeFiber

@[expose] public section

/-!
# Summing observations of a graph operator

A single vertical derivative or a weighted L² norm is measured after
the full sum at each output frequency. The input majorant can treat
the distinguished slot separately.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

def fiberSum (g : (ι → ℤ) → ℝ) (j : ℤ) := ∑' k : Tuples ι j, g k

theorem fiberSum_hasSum {g : (ι → ℤ) → ℝ} {B : ℝ} (h : HasSum g B) :
    HasSum (fiberSum g) B := by
  let f := fun k : ι → ℤ => ∑ i, k i
  let e (j : ℤ) : Tuples ι j ≃ ↥(f ⁻¹' {j}) := Equiv.subtypeEquivRight fun _ => eq_comm
  have he : fiberSum g = fun j => ∑' k : ↥(f ⁻¹' {j}), g k := by
    funext j
    exact (e j).tsum_eq (fun k => g k)
  rw [he]
  exact h.tsum_fiberwise f

structure Majorized (v : ℤ → T → ℝ) (g : (ι → ℤ) → ℝ) (B : ℝ) : Prop where
  terms : HasSum g B
  fibers : ∀ j : ℤ, Summable (fun k : Tuples ι j => g k)
  pointwise : ∀ j t, v j t ≤ fiberSum g j
  absolute : Summable (fun j => ⨆ t, v j t)
  total : (∑' j, ⨆ t, v j t) ≤ B

theorem Family.observed (F : Family G U W E m)
    (u : ∀ i, Space G K (U i) E m) (L : Jet E m →L[ℂ] Y)
    (p : ℤ → T → ℝ) (hp : ∀ j t, 0 ≤ p j t)
    {g : (ι → ℤ) → ℝ} {B : ℝ} (hg : HasSum g B) (h₀ : ∀ k, 0 ≤ g k)
    (hb : ∀ k t, p (∑ i, k i) t * ‖L (F.symbol k (paths u k) t)‖ ≤ g k) :
    Majorized (fun j t => p j t * ‖L (coeff (F.operator K u) j t)‖) g B := by
  have hs (j : ℤ) : Summable (fun k : Tuples ι j => g k) :=
    hg.summable.subtype (fun k => j = ∑ i, k i)
  let v := fun j t => p j t * ‖L (coeff (F.operator K u) j t)‖
  have ht (j : ℤ) (t : T) : v j t ≤ fiberSum g j := by
    let P := (↑(p j t) : ℂ) • L.comp (ContinuousMap.evalCLM ℂ t)
    have he (a : C(T, Jet E m)) : ‖P a‖ = p j t * ‖L (a t)‖ := by
      rw [show P a = (↑(p j t) : ℂ) • L (a t) from rfl, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (hp j t)]
    have hh (k : Tuples ι j) : ‖P (F.input u j k)‖ ≤ g k := by
      rw [he]
      exact (congrArg (fun n => p n t * ‖L (F.input u j k t)‖) k.property).trans_le (hb k t)
    have hz := tail_bound (P.hasSum (F.fiber u j)) (hs j).hasSum hh ∅
    simp only [Finset.sum_empty, sub_zero, he] at hz
    exact hz
  have hh (j) : (⨆ t, v j t) ≤ fiberSum g j :=
    Real.iSup_le (ht j) (tsum_nonneg fun _ => h₀ _)
  have hf := fiberSum_hasSum hg
  have hv := Summable.of_nonneg_of_le
    (fun j => Real.iSup_nonneg fun t => mul_nonneg (hp j t) (norm_nonneg _)) hh hf.summable
  exact ⟨hg,hs,ht,hv,hasSum_le hh hv.hasSum hf⟩

def convolutionMajor (B : ℝ) (g : ι → ℤ → ℝ) (k : ι → ℤ) :=
  B * ∏ i, g i (k i)

theorem convolutionMajor_sum (B : ℝ) {g : ι → ℤ → ℝ} (h : ∀ i, Summable (g i)) :
    HasSum (convolutionMajor B g) (B * ∏ i, ∑' j, g i j) := by
  obtain ⟨hs,he⟩ := tuple_sum (f := g) fun i => (h i).norm
  exact (hs.of_norm.hasSum_iff.mpr he).mul_left B

/-- Each input may use its own clock. -/
theorem Family.observed_product (F : Family G U W E m)
    (u : ∀ i, Space G K (U i) E m) (L : Jet E m →L[ℂ] Y)
    (p : ℝ → ℝ) (hp : ∀ k, 0 ≤ p k)
    {g : ι → ℤ → ℝ} {B : ℝ} (hg : ∀ i, Summable (g i)) (h₀ : ∀ i j, 0 ≤ g i j)
    (hB : 0 ≤ B) (cost : ι → ℤ → T → ℝ) (hc : ∀ i j t, 0 ≤ cost i j t)
    (hi : ∀ i j t, (atFreq (U i) K (G.freq j)).factor (G.freq j) t * cost i j t ≤ g i j)
    (hb : ∀ k t, p (∑ i, G.freq (k i)) * ‖L (F.symbol k (paths u k) t)‖ ≤
      B * ∏ i, cost i (k i) t) :
    Majorized (fun j t => (atFreq W K (G.freq j)).factor (G.freq j) t * p (G.freq j) *
      ‖L (coeff (F.operator K u) j t)‖) (convolutionMajor B g) (B * ∏ i, ∑' j, g i j) := by
  refine F.observed u L (fun j t => (atFreq W K (G.freq j)).factor (G.freq j) t * p (G.freq j))
    (fun j t => mul_nonneg ((atFreq W K _).factor_pos _ _).le (hp _))
    (convolutionMajor_sum B hg)
    (fun k => mul_nonneg hB (Finset.prod_nonneg fun i _ => h₀ i _)) ?_
  intro k t
  rw [Grid.freq_sum, mul_assoc]
  refine (mul_le_mul (factor_sum K (fun i => G.freq (k i)) t (F.radius t) (F.time t))
    (hb k t) (mul_nonneg (hp _) (norm_nonneg _))
    (Finset.prod_nonneg fun _ _ => ((atFreq _ _ _).factor_pos _ _).le)).trans ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => mul_nonneg ((atFreq _ _ _).factor_pos _ _).le (hc i _ t))
    (fun i _ => hi i _ t)) hB

end GsqgSingular.Horizontal.Capped
