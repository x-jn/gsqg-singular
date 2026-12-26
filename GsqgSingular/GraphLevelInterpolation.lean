/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelBoundedStep

@[expose] public section

/-!
# Uniform convergence of spatial derivatives on both closed bands

A bounded next derivative and uniform convergence of the values suffice.
The vertical finite difference is taken towards the longer side of the
component. This also works at the four boundary lines.
-/

noncomputable section
open Set Metric Filter
open scoped ContDiff
namespace GsqgSingular.GraphLevel.Estimates

variable {e h C d r : ℝ} {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem finite_difference {s : Set Point} {f : Point → F}
    {A : Point → Point →L[ℝ] F} (hs : Convex ℝ s)
    (hf : ∀ p ∈ s, HasFDerivWithinAt f (A p) s p)
    (ha : ∀ p ∈ s, ∀ q ∈ s, ‖A q - A p‖ ≤ C * ‖q-p‖)
    (hb : ∀ p ∈ s, ‖f p‖ ≤ d) (hc : 0 ≤ C) (hh : 0 < h)
    (hr : 2*d + C*h*h ≤ h*r) {p v : Point} (hp : p ∈ s)
    (hv : ‖v‖ = 1) (hq : p + h • v ∈ s) : ‖A p v‖ ≤ r := by
  let q := p + h • v
  have he : q-p = h • v := add_sub_cancel_left _ _
  have hn : ‖q-p‖ = h := by rw [he,norm_smul,Real.norm_of_nonneg hh.le,hv,mul_one]
  have h₁ : p ∈ s ∩ closedBall p h := ⟨hp,mem_closedBall_self hh.le⟩
  have h₂ : q ∈ s ∩ closedBall p h :=
    ⟨hq,mem_closedBall.mpr (by rw [dist_eq_norm,hn])⟩
  have ht := (hs.inter (convex_closedBall p h)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (s := s ∩ closedBall p h) (f := f) (φ := A p) (f' := A) (C := C*h)
    (fun x (hx : x ∈ s ∩ closedBall p h) => (hf x hx.1).mono inter_subset_left)
    (fun x (hx : x ∈ s ∩ closedBall p h) => (ha p hp x hx.1).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact mem_closedBall.mp hx.2) hc)) h₁ h₂
  rw [hn] at ht
  have hz : ‖A p (q-p)‖ ≤ h*r := by
    refine (norm_le_norm_sub_add _ (f q - f p)).trans ?_
    rw [norm_sub_rev]
    exact (add_le_add ht ((norm_sub_le _ _).trans (add_le_add (hb q hq) (hb p hp)))).trans
      (by linarith)
  rw [he,map_smul,norm_smul,Real.norm_of_nonneg hh.le] at hz
  exact le_of_mul_le_mul_left hz hh

private theorem two_directions {A : Point →L[ℝ] F} (hr : 0 ≤ r)
    (ha : ‖A (1,0)‖ ≤ r) (hb : ‖A (0,1)‖ ≤ r) : ‖A‖ ≤ r+r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hr hr)
  intro v
  have he : v = v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,add_mul,mul_comm r]
  exact add_le_add (mul_le_mul (norm_fst_le v) ha (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) hb (norm_nonneg _) (norm_nonneg _))

theorem derivative_small {f : Point → F} {A : Point → Point →L[ℝ] F}
    (hf : ∀ p ∈ domain e, HasFDerivWithinAt f (A p) (domain e) p)
    (ha : ∀ s ⊆ domain e, Convex ℝ s → ∀ p ∈ s, ∀ q ∈ s, ‖A q - A p‖ ≤ C * ‖q-p‖)
    (hb : ∀ p ∈ domain e, ‖f p‖ ≤ d) (hc : 0 ≤ C) (hh : 0 < h) (he : h ≤ e)
    (hr : 0 ≤ r) (ht : 2*d + C*h*h ≤ h*r) (p : Point) (hp : p ∈ domain e) :
    ‖A p‖ ≤ r+r := by
  obtain ⟨c,hy,hs⟩ : ∃ c : ℝ, p.2 ∈ Icc (c-e) (c+e) ∧ Icc (c-e) (c+e) ⊆ bands e := by
    rcases (show p.2 ∈ bands e from hp.2) with hy|hy
    · exact ⟨1,hy,subset_union_left⟩
    · exact ⟨-1,hy,subset_union_right⟩
  let s : Set Point := univ ×ˢ Icc (c-e) (c+e)
  have hs' : s ⊆ domain e := fun _ hx => ⟨trivial,hs hx.2⟩
  have hv : Convex ℝ s := convex_univ.prod (convex_Icc _ _)
  have ht' {v : Point} (hv' : ‖v‖ = 1) (hq : (p+h • v).2 ∈ Icc (c-e) (c+e)) :
      ‖A p v‖ ≤ r :=
    finite_difference hv (fun x hx => (hf x (hs' hx)).mono hs') (ha s hs' hv)
      (fun x hx => hb x (hs' hx)) hc hh ht ⟨trivial,hy⟩ hv' ⟨trivial,hq⟩
  apply two_directions hr
  · apply ht' (by simp [Prod.norm_def])
    simpa only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero] using hy
  · rcases le_total p.2 c with hle|hle
    · apply ht' (by simp [Prod.norm_def])
      change p.2 + h * 1 ∈ Icc (c-e) (c+e)
      exact ⟨by linarith [hy.1],by linarith⟩
    · rw [← norm_neg,← map_neg]
      apply ht' (by simp [Prod.norm_def])
      change p.2 + h * -1 ∈ Icc (c-e) (c+e)
      exact ⟨by linarith,by linarith [hy.2]⟩

end GsqgSingular.GraphLevel.Estimates
