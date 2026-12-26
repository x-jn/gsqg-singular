/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSliceData

@[expose] public section

/-!
# Dimension of the real span of all growing smooth physical eigenmodes

The upper bound comes from the partial Fourier transform of every
exponential solution, with no ansatz on spatial form. The lower bound
comes from independent real quadratures of the growing blocks.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α δ L ε b c d D R : ℝ} {φ : ℝ → ℝ}
  {S : ℕ → RingSpace L →L[ℂ] RingSpace L}

theorem fieldSpan_embed (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hs : positiveBlocks φ α L δ b c d D S) :
    let E := fieldSpan α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
    ∃ J : E →ₗ[ℝ] growingSpan S, Function.Injective J ∧ ∀ f : E, Projects L δ f (J f) := by
  intro E
  have H (f : E) := fieldSpan_projects ha hu hL hδ hper he p hs f.property
  choose T hT using fun f : E => (H f).2.2.2
  let J : E →ₗ[ℝ] growingSpan S := {
    toFun := T
    map_add' := by
      intro f g
      exact Subtype.ext ((hT (f+g)).unique ((hT f).add (hT g) (H f).1 (H g).1))
    map_smul' := by
      intro a f
      exact Subtype.ext ((hT (a • f)).unique ((hT f).smul a)) }
  refine ⟨J,?_,hT⟩
  apply (injective_iff_map_eq_zero J).mpr
  intro f hf
  have hx : Projects L δ f (J f) := hT f
  rw [hf] at hx
  exact Subtype.ext (hx.injective (H f).1 (H f).2.1 hδ
    (by linarith) hper (H f).2.2.1)

theorem fieldSpan_dimension (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (s : Scales (α-1) R ε) (p : Bump ε φ)
    [IsProbabilityMeasure (density φ)] (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → δ*n < c →
      Growing (density φ) (periodicWeak (density φ) α L (δ*n)))
    (hs : positiveBlocks φ α L δ b c d D S) :
    let E := fieldSpan α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
    Module.Finite ℝ E ∧ Module.finrank ℝ E = 2*latticeCount c δ := by
  intro E
  obtain ⟨J,hJ,_⟩ := fieldSpan_embed ha hu (by linarith [two_le_pi]) hδ hper s.thin p hs
  obtain ⟨hfin,hsize⟩ := growingSpan_size hδ fun j => (hs j).2
  have : Module.Finite ℝ (growingSpan S) := hfin
  have hE : Module.Finite ℝ E := Module.Finite.of_injective J hJ
  refine ⟨hE,le_antisymm ((LinearMap.finrank_le_finrank_of_injective hJ).trans_eq hsize) ?_⟩
  let I := Fin (latticeCount c δ)
  obtain ⟨w,v,r,h₀,h₁,h₂,_,hi⟩ := counted_modes ha hu s p hL hδ hper hc h
  have hm (i : I ⊕ I) : w i 0 ∈ E :=
    Submodule.subset_span (show w i 0 ∈ growingFields α (steadyScalar φ α L δ)
      (steadyVelocity φ α L δ) from ⟨r i,h₁ i,w i,v i,h₀ i,rfl,h₂ i⟩)
  have hli : LinearIndependent ℝ (fun i : I ⊕ I => (⟨w i 0,hm i⟩ : E)) :=
    LinearIndependent.of_comp E.subtype (hi 0)
  simpa only [I,Fintype.card_sum,Fintype.card_fin,two_mul] using hli.fintype_card_le_finrank

theorem physical_count (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ (C d D : ℝ), 0 < C ∧ 0 < d ∧ 0 < D ∧
      ∀ᶠ L : ℝ in atTop,
      let δ := 2*π/L
      let f := steadyScalar φ α L δ
      let u := steadyVelocity φ α L δ
      0 < δ ∧ δ*L = 2*π ∧ mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      ∃ c > 0, |c-b| ≤ C*δ^(α+1) ∧ signedBlocks φ α L δ b c d D ∧
        Module.Finite ℝ (fieldSpan α f u) ∧
        Module.finrank ℝ (fieldSpan α f u) = 2*latticeCount c δ := by
  intro b
  obtain ⟨C,d,D,hC,hd,hD,h⟩ := scalar_lattice ha hu s p
  refine ⟨C,d,D,hC,hd,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop (10*π),positive_shear ha hu s p] with L hl hL hβ
  intro δ f u
  have hL' : 10 < L := by linarith [two_le_pi]
  have hδ : 0 < δ := div_pos two_pi_pos (by linarith)
  have hper : δ*L = 2*π := div_mul_cancel₀ _ (by linarith)
  obtain ⟨c,hc,hw,ht,hs⟩ := hl δ hδ hper
  obtain ⟨S,hS,_⟩ := signedBlocks.positive hs hδ
  refine ⟨hδ,hper,steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu hL' hδ hper s.thin p hT,?_,c,hc,hw,hs,
    fieldSpan_dimension ha hu hL hδ hper s p hc (fun n hn => (ht n hn).mpr) hS⟩
  unfold u
  rw [steady_matrix ha hu hL hδ hper s p]
  simp only [mul_one]
  exact (half_pos (Band.beta_pos s p.profile)).trans hβ

end GsqgSingular.Riesz
