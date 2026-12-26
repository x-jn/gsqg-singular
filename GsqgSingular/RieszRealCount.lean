/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRingSpectrum
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Real dimension of the growing Fourier data

A real datum is encoded by its strictly positive horizontal coefficients,
with index zero here denoting frequency one. The zero Fourier block vanishes
on a growing eigenvector, and the negative coefficients are determined by
conjugation. We impose no summability on the data in this argument.
In fact each eigenvector is supported on a common finite set of modes.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {P : F →L[ℂ] F} {k b c d D : ℝ}

theorem positive_in_spectrum {r : ℝ} {x : F} (hx : x ≠ 0) (he : P x = (r:ℂ) • x) :
    (r:ℂ) ∈ spectrum ℂ P := by
  rw [spectrum_shift]
  exact fun h => hx (h.1 (by rw [map_zero,spectralShift_apply,he,sub_self]))

theorem BlockSpectrum.stable (h : BlockSpectrum P k b c d D) (hk : c ≤ k)
    {r : ℝ} (hr : 0 < r) {x : F} (he : P x = (r:ℂ) • x) : x = 0 := by
  by_contra hx
  exact hr.ne' (h.2.1 hk _ (positive_in_spectrum hx he))

theorem BlockSpectrum.growing_line (h : BlockSpectrum P k b c d D) (hk : k < c) :
    ∃ x ≠ 0, (∃ r > (0:ℝ), P x = (r:ℂ) • x) ∧
      ∀ (s : ℝ), 0 < s → ∀ y, P y = (s:ℂ) • y → ∃ a : ℂ, y = a • x := by
  obtain ⟨r,hr,_,hs⟩ := h.2.2 hk
  have hz : (r:ℂ).re ≠ 0 := hr.ne'
  obtain ⟨x,hx,he,hh⟩ := (h.1 _ hz ((hs _ hz).mpr (Or.inl rfl))).1
  refine ⟨x,hx,⟨r,hr,he⟩,fun s h₁ y hy => ?_⟩
  by_cases hm : y = 0
  · exact ⟨0,by rw [hm,zero_smul]⟩
  rcases (hs (s:ℂ) h₁.ne').mp (positive_in_spectrum hm hy) with h₂|h₂
  · exact hh y (by rw [hy,h₂])
  have h₃ := congrArg Complex.re h₂
  simp only [Complex.ofReal_re,Complex.neg_re] at h₃
  linarith

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {N : ℕ}

def GrowingData (S : ℕ → F →L[ℂ] F) : Set (ℕ → F) :=
  {x | ∃ r > (0:ℝ), ∀ j, S j (x j) = (r:ℂ) • x j}

def growingSpan (S : ℕ → F →L[ℂ] F) :=
  Submodule.span ℝ (GrowingData S)

def onePerMode (u : Fin N → F) : (Fin N → ℂ) →ₗ[ℝ] (ℕ → F) where
  toFun a j := if hj : j < N then a ⟨j,hj⟩ • u ⟨j,hj⟩ else 0
  map_add' a b := by
    funext j
    by_cases hj : j < N <;> simp [hj,add_smul]
  map_smul' r a := by
    funext j
    by_cases hj : j < N
    · simp only [hj,dite_eq_left,Pi.smul_apply,RingHom.id_apply,smul_assoc]
    simp [hj]

omit [CompleteSpace F] in
theorem onePerMode_apply (u : Fin N → F) (a : Fin N → ℂ) (i : Fin N) :
    onePerMode u a i.val = a i • u i := dite_eq_left i.isLt

omit [CompleteSpace F] in
theorem onePerMode_injective {u : Fin N → F} (hu : ∀ i, u i ≠ 0) :
    Function.Injective (onePerMode u) := by
  intro a b he
  funext i
  have h := congrFun he i.val
  rw [onePerMode_apply,onePerMode_apply] at h
  exact smul_left_injective ℂ (hu i) h

omit [CompleteSpace F] in
theorem onePerMode_range {u : Fin N → F} {S : ℕ → F →L[ℂ] F}
    (hv : ∀ i : Fin N, ∃ r > (0:ℝ), S i.val (u i) = (r:ℂ) • u i)
    (hl : ∀ i : Fin N, ∀ (s : ℝ), 0 < s → ∀ y, S i.val y = (s:ℂ) • y →
      ∃ a : ℂ, y = a • u i)
    (hz : ∀ j : ℕ, N ≤ j → ∀ (s : ℝ), 0 < s → ∀ y, S j y = (s:ℂ) • y → y = 0) :
    growingSpan S = LinearMap.range (onePerMode u) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro x ⟨r,hr,he⟩
    choose a ha using fun i : Fin N => hl i r hr _ (he i.val)
    refine ⟨a,?_⟩
    funext j
    by_cases hj : j < N
    · exact (onePerMode_apply u a ⟨j,hj⟩).trans (ha _).symm
    have h := hz j (le_of_not_gt hj) r hr _ (he j)
    exact (dite_eq_right hj).trans h.symm
  rintro _ ⟨a,rfl⟩
  have hdecomp : a = ∑ i : Fin N, Pi.single i (a i) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [hdecomp,map_sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.subset_span
  obtain ⟨r,hr,he⟩ := hv i
  refine ⟨r,hr,fun j => ?_⟩
  by_cases hj : j < N
  · let l : Fin N := ⟨j,hj⟩
    change S l.val (onePerMode u _ l.val) = (r:ℂ) • (onePerMode u _ l.val)
    rw [onePerMode_apply]
    by_cases hi : l = i
    · subst i
      rw [map_smul,he,smul_comm]
    simp [hi]
  simp [onePerMode,hj]

theorem growingSpan_size {S : ℕ → F →L[ℂ] F} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j : ℕ, BlockSpectrum (S j) (δ*((j+1:ℕ):ℝ)) b c d D) :
    Module.Finite ℝ (growingSpan S) ∧ Module.finrank ℝ (growingSpan S) = 2 * latticeCount c δ := by
  have he (j : ℕ) : δ*((j+1:ℕ):ℝ) < c ↔ j < latticeCount c δ :=
    latticeCount_iff hδ (Nat.succ_pos j)
  choose u hu hv hl using fun i : Fin (latticeCount c δ) =>
    (h i.val).growing_line ((he _).mpr i.isLt)
  have hz : ∀ j : ℕ, latticeCount c δ ≤ j → ∀ (s : ℝ), 0 < s →
      ∀ y, S j y = (s:ℂ) • y → y = 0 :=
    fun j hj _ hs _ hy => (h j).stable
      (le_of_not_gt fun ht => hj.not_gt ((he _).mp ht)) hs hy
  rw [onePerMode_range hv hl hz]
  constructor
  · let e := LinearEquiv.ofInjective (onePerMode u) (onePerMode_injective hu)
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  rw [LinearMap.finrank_range_of_inj (onePerMode_injective hu),
    Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex,mul_comm]

theorem growingSpan_dimension {S : ℕ → F →L[ℂ] F} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j : ℕ, BlockSpectrum (S j) (δ*((j+1:ℕ):ℝ)) b c d D) :
    Module.finrank ℝ (growingSpan S) = 2 * latticeCount c δ := by
  exact (growingSpan_size hδ h).2

end General

end GsqgSingular.Riesz
