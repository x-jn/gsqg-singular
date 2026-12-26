/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentBracket
public import GsqgSingular.Gradient

@[expose] public section

/-!
# The finite-order test seminorm

The least nonnegative majorant is used only after proving that the
set of majorants is nonempty. This works for arbitrary bounded
direction sets, including nonclosed unions of propagated balls.
-/

noncomputable section
open Set
open scoped ContDiff

namespace GsqgSingular.BareTangent

variable {S : Set Point} {V : Point → Set Point}
variable {A R M N δ h B : ℝ} {f g : Field} {m k : ℕ}

theorem periodic_jet (hf : Periodic f) (k : ℕ) : Periodic (iteratedFDeriv ℝ k f) := by
  intro x q
  have he : (fun z => f (z + lattice q)) = f := funext (fun z => hf z q)
  rw [← iteratedFDeriv_comp_add_right, he]

theorem uniform_jet (hf : SmoothPeriodic f) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have hc : Continuous (iteratedFDeriv ℝ k f) := hf.1.continuous_iteratedFDeriv (by simp)
  obtain ⟨M,hM⟩ := Gradient.cell_compact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro x
  obtain ⟨y,hy,q,rfl⟩ := Quotient.exists_cell x
  rw [periodic_jet hf.2 k]
  exact (hM y hy).trans (le_max_right _ _)

theorem Bound.global (h : Bound S V A m f M) (hM : 0 ≤ M) (hs : tsupport f ⊆ S) (x : Point) :
    |f x| ≤ M := by
  by_cases hx : x ∈ S
  · exact h.value hx
  have he : f x = 0 := by
    by_contra hn
    exact hx (hs (subset_closure hn))
  rw [he, abs_zero]
  exact hM

theorem Bound.weaken (h : Bound S V A m f M) (hA : 0 ≤ A) (hle : M ≤ N) :
    Bound S V A m f N := fun k hk z hz v hv =>
  (h k hk z hz v hv).trans (mul_le_mul_of_nonneg_right hle (weight_nonneg hA _))

theorem uniform_test (hf : SmoothPeriodic f) (hA : 0 < A) (hR : 0 ≤ R)
    (hv : ∀ z ∈ S, ∀ v ∈ V z, ‖v‖ ≤ R) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ Bound S V A m f M := by
  choose U hU hjet using uniform_jet hf
  let L := fun k => U k * R ^ k / weight A k
  have hL (k : ℕ) : 0 ≤ L k :=
    div_nonneg (mul_nonneg (hU _) (pow_nonneg hR _)) (weight_pos hA _).le
  refine ⟨∑ k ∈ Finset.range (m+1), L k, Finset.sum_nonneg (fun k _ => hL k), ?_⟩
  intro k hk z hz v he
  rw [← Real.norm_eq_abs, ← div_le_iff₀ (weight_pos hA _)]
  refine le_trans ?_ (Finset.single_le_sum (f := L) (fun k _ => hL k)
    (Finset.mem_range.mpr (show k < m+1 by omega)))
  apply div_le_div_of_nonneg_right _ (weight_pos hA k).le
  refine ((iteratedFDeriv ℝ k f z).le_opNorm v).trans ?_
  refine mul_le_mul (hjet _ _) ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (hU _)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖v i‖)
    (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun i _ => hv _ hz _ (he i))

def size (S : Set Point) (V : Point → Set Point) (A : ℝ) (m : ℕ) (f : Field) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ Bound S V A m f M}

theorem Bound.size_le (h : Bound S V A m f M) (hM : 0 ≤ M) : size S V A m f ≤ M :=
  csInf_le ⟨0, fun _ hm => hm.1⟩ ⟨hM,h⟩

theorem size_spec (hf : SmoothPeriodic f) (hA : 0 < A) (hR : 0 ≤ R)
    (hv : ∀ z ∈ S, ∀ v ∈ V z, ‖v‖ ≤ R) (m : ℕ) :
    0 ≤ size S V A m f ∧ Bound S V A m f (size S V A m f) := by
  have hne : {M : ℝ | 0 ≤ M ∧ Bound S V A m f M}.Nonempty :=
    uniform_test hf hA hR hv m
  refine ⟨le_csInf hne (fun _ hm => hm.1), ?_⟩
  intro k hk z hz v h
  rw [← div_le_iff₀ (weight_pos hA k)]
  exact le_csInf hne (fun M hm => (div_le_iff₀ (weight_pos hA k)).mpr (hm.2 k hk _ hz _ h))

theorem size_mono (hf : SmoothPeriodic f) (hA : 0 < A) (hR : 0 ≤ R)
    (hv : ∀ z ∈ S, ∀ v ∈ V z, ‖v‖ ≤ R) (hk : k ≤ m) :
    size S V A k f ≤ size S V A m f := by
  obtain ⟨hn,h⟩ := size_spec hf hA hR hv m
  exact (h.lower hk).size_le hn

theorem jet_scaled (f : Field) (z : Point) (s : ℝ) (v : Fin k → Point) :
    iteratedFDeriv ℝ k f z (fun i => s • v i) = s ^ k * iteratedFDeriv ℝ k f z v := by
  simpa [smul_eq_mul] using
    (iteratedFDeriv ℝ k f z).map_smul_univ (fun _ => s) v

theorem jet_transfer (h : Bound S V A m f M) {z : Point} (hz : z ∈ S)
    (hk : k ≤ m) {s : ℝ} (hs : 0 < s) (v : Fin k → Point)
    (hv : ∀ i, s⁻¹ • v i ∈ V z) :
    |iteratedFDeriv ℝ k f z v| ≤ s^k * (M * weight A k) := by
  have h' := h k hk z hz (fun i => s⁻¹ • v i) hv
  rw [jet_scaled, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hs) _), inv_pow,
    inv_mul_le_iff₀ (pow_pos hs _)] at h'
  exact h'

theorem physical_jets (h : Bound S V A m f M) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hs : tsupport f ⊆ S) (hδ : 0 < δ) (hB : 0 < B)
    (hin : ∀ x ∈ S, ∀ v, PV.radius v ≤ δ / B → v ∈ V x)
    (hk : k ≤ m) (x : Point) (v : Fin k → Point) (hv : ∀ i, PV.radius (v i) ≤ 1) :
    δ^k * |iteratedFDeriv ℝ k f x v| ≤ B^k * (M * weight A k) := by
  by_cases hx : x ∈ S
  · have ht := jet_transfer h hx hk (div_pos hB hδ) v (fun i => hin x hx _ (by
      rw [euclidean_smul, inv_div, abs_of_pos (div_pos hδ hB)]
      exact mul_le_of_le_one_right (div_pos hδ hB).le (hv i)))
    refine (mul_le_mul_of_nonneg_left ht (pow_pos hδ _).le).trans_eq ?_
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hδ.ne']
  have he : iteratedFDeriv ℝ k f x = 0 := by
    by_contra hne
    exact hx (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) k hne))
  simp only [he, zero_apply, abs_zero, mul_zero]
  exact mul_nonneg (pow_pos hB _).le (mul_nonneg hM (weight_nonneg hA _))

end GsqgSingular.BareTangent
