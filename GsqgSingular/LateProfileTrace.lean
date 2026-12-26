/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfile
public import GsqgSingular.GlobalEnergyDefs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Joining data for the early profile

The comparison constant depends on the bump, order and graph bound.
Only the difference of the two scalar profiles has compact support.
The graph height tests are needed only at the joining time.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates
open GlobalEnergy (Word jet axis step SupBound)

/-- Finite-regularity version of GlobalEnergy.jet_le_iterated. -/
theorem jet_estimate (w : Word) {f : Field} (hf : ContDiff ℝ w.length f) (x : Point) :
    |jet 1 w f x| ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  induction w using List.reverseRecOn generalizing f with
  | nil => simp only [jet,List.length_nil,norm_iteratedFDeriv_zero,Real.norm_eq_abs,le_refl]
  | append_singleton w i ih =>
    rw [List.length_append,List.length_singleton] at hf
    rw [GlobalEnergy.jet_snoc,List.length_append,List.length_singleton]
    have hd := hf.fderiv_right (m := w.length) (by simp)
    refine (ih (f := step 1 i f) (hd.clm_apply contDiff_const)).trans ?_
    have h : ‖(1:ℝ) • axis i‖ = 1 := by cases i <;> simp [axis,Prod.norm_def]
    have hb := norm_iteratedFDeriv_clm_apply_const (n := w.length) (x := x)
      (c := (1:ℝ) • axis i) hd.contDiffAt le_rfl
    rw [norm_iteratedFDeriv_fderiv,h,one_mul] at hb
    exact hb

theorem of_spatial {m : ℕ} {f : Field} {D : ℝ}
    (hf : ContDiff ℝ m f) (h : ∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ D) :
    SupBound 1 m f D :=
  fun w hw x => (jet_estimate w (hf.of_le (by exact_mod_cast hw)) x).trans (h _ hw x)

/-- A single order of the early terminal data, in the derivative conventions
of early transport and the compactly supported energy estimate. -/
theorem joining_trace {e B : ℝ} {φ : ℝ → ℝ} (h : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (m : ℕ) (hB : 0 ≤ B) :
    ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
    ∀ {I J : Set ℝ} {Z Z' : Event → ℝ} {lam lam' : ℝ → ℝ} {t t' R d : ℝ},
      Admissible e I (signedDensity φ) Z → UniqueDiffOn ℝ I → t ∈ I →
      Admissible e J (signedDensity φ) Z' → t' ∈ J →
      Thin e Z t → Thin e Z' t' →
      (∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) →
      Bounded (domain e) (m+1) B (rescale Z t (lam t)) →
      Bounded (domain e) (m+1) B (rescale Z' t' (lam' t')) →
      0 ≤ d → Bounded (domain e) m d (rescale Z t (lam t) - rescale Z' t' (lam' t')) →
      (∀ X, R < |X| → ∀ y ∈ bands e, Z ((t,lam t*X),y) = Z' ((t',lam' t'*X),y)) →
      let g := scalarPath (signedDensity φ) lam Z t
      let b := scalarPath (signedDensity φ) lam' Z' t'
      let u := g - b
      ContDiff ℝ (m+1:ℕ) g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ G) ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Even g ∧
      (∀ x, |x.2| ≤ 86/100 → g x = 1) ∧ (∀ x, 114/100 ≤ |x.2| → g x = 0) ∧
      (∀ x, R < |x.1| → g x = b x) ∧ tsupport u ⊆ Icc (-R,-2) (R,2) ∧
      ContDiff ℝ m u ∧ (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C*d) ∧
      0 ≤ C*d ∧ SupBound 1 m u (C*d) := by
  obtain ⟨C,hC,hcomp⟩ := profile_difference h he he' m hB
  obtain ⟨G,hG,hreg⟩ := spatial_estimate h he he' m hB
  refine ⟨C,G,hC,hG,?_⟩
  intro I J Z Z' lam lam' t t' R d A hi ht A' ht' hz hz' ho hf hf' hd heq hl g b u
  have hn := normalized h he'
  obtain ⟨hrange,heven,hcore,hext⟩ := shape_of_profile (lam := lam) A hn hi ht hz ho
  obtain ⟨hg,hgrad⟩ := hreg I Z lam t A ht hf
  obtain ⟨hu,hbound⟩ := hcomp I J Z Z' lam lam' t t' A ht A' ht' hf hf' d hd heq
  refine ⟨hg,?_,hrange,heven,hcore,hext,fun x hx => agrees_at A A' x (hl x.1 hx),
    (localized A A' hn hz hz' hl).trans (shell_subset R),hu,hbound,
    mul_nonneg hC hd,of_spatial hu hbound⟩
  intro x
  rw [← norm_iteratedFDeriv_one]
  exact hgrad 1 (by omega) x

end GsqgSingular.LateProfile
