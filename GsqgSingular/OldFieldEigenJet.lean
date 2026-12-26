/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldDisplaced
public import GsqgSingular.BandSmoothJet
public import GsqgSingular.Horizontal.VerticalSmooth

@[expose] public section

/-!
# Leading eigenmode with no derivative loss on the displacement error

A first vertical jet of the selected smooth wave suffices. The
displacement remainder enters only through its supremum on the two
original bands. This also covers amplitude zero before the late stage.
-/

noncomputable section
open Set Filter MeasureTheory
namespace GsqgSingular.OldField
open GraphLevel FirstProfile
open GraphKernel (firstWave)
open Horizontal Horizontal.VerticalJet

variable {α e f μ B D E K r s x y : ℝ} {p φ lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {u : ℝ → ℂ}

theorem jet_lipschitz (he : 0 < e) (he' : e ≤ 1/10) (hu : Band.JetBound e u 1 K)
    (hx : x ∈ bands e) (hy : y ∈ bands e) : ‖u x-u y‖ ≤ 2*K*|x-y| := by
  have hK := hu.nonneg
  have hd {z} (hz : z ∈ bands e) : z ∈ domain e := hz.elim Or.inr Or.inl
  have h₀ (h : 1 ≤ |x-y|) : ‖u x-u y‖ ≤ 2*K*|x-y| :=
    (norm_sub_le _ _).trans ((add_le_add (hu.bound x (hd hx)) (hu.bound y (hd hy))).trans
      (by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) h))
  obtain ⟨v,hv,heq⟩ := hu
  have h₁ {J : Set ℝ} (hj : J ⊆ bands e) (hc : Convex ℝ J) (h₁ : x ∈ J) (h₂ : y ∈ J) :
      ‖u x-u y‖ ≤ 2*K*|x-y| := by
    have hder (z) (hz : z ∈ J) : HasDerivWithinAt (value 0 v) (value 1 v z) J z :=
      (deriv_component _ _ (domain_geometry he he').1 v (n := 0) (by decide)
        (hd (hj hz))).mono (fun _ h => hd (hj h))
    have hnorm (z) (_ : z ∈ J) : ‖value 1 v z‖ ≤ 2*K :=
      (value_le _ _ _).trans ((norm_component_le _ _ _ _).trans (hv.trans (by linarith)))
    rw [← heq (hd hx),← heq (hd hy),← Real.norm_eq_abs]
    exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le hder hnorm h₂ h₁
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact h₁ subset_union_left (convex_Icc _ _) hx hy
  · exact h₀ (le_trans (by linarith [show 1-e ≤ x from hx.1,show y ≤ -1+e from hy.2])
      (le_abs_self _))
  · exact h₀ (le_trans (by linarith [show x ≤ -1+e from hx.2,show 1-e ≤ y from hy.1])
      (neg_le_abs _))
  · exact h₁ subset_union_right (convex_Icc _ _) hx hy

theorem graph_mode_error (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : s ∈ I) (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hr : 0 ≤ r) (hr' : r*(8*K) ≤ 1/2)
    (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hd : ∀ y z, |signedDensity φ y - signedDensity φ z| ≤ D*|y-z|)
    (lam : ℝ → ℝ) (z : Point)
    (hm : ∀ y ∈ bands e, |Z ((s,lam s*z.1),y) - r * firstWave u (lam s*z.1,y)| ≤ E) :
    |slice (W (signedDensity φ) lam Z) s z - strip φ z -
      r * harmonic (lam s) (signedDensity φ) u z| ≤ 8*B*E + (64*B*K+32*D)*r^2 := by
  have hm₁ : Measurable (waveCos u) :=
    measurable_const.mul (Complex.continuous_re.measurable.comp h.smooth.continuous.measurable)
  have hm₂ : Measurable (waveSin u) :=
    measurable_const.mul (Complex.continuous_im.measurable.comp h.smooth.continuous.measurable)
  have hK := hj.nonneg
  rw [graph_eq,strip,← zero_column hp A.narrow,harmonic_mode_eq]
  have hl (y z : ℝ) (hy : signedDensity φ y ≠ 0) (hz : signedDensity φ z ≠ 0) :
      |waveCos u y - waveCos u z| + |waveSin u y - waveSin u z| ≤ 8*K*|y-z| := by
    refine (wave_diff _ _ _).trans ?_
    linarith only [jet_lipschitz A.positive A.narrow hj (supported A hy) (supported A hz)]
  refine (graph_taylor (Z := fun q => Z ((s,lam s*q.1),q.2)) (κ := lam s)
    A.integrable hm₁ hm₂ (by norm_num : (0:ℝ) ≤ 4) hB hD (by positivity : 0 ≤ 8*K)
    hE hr hr' hb hd (fun _ hy => eigen_amplitude A h hy) hl z
    (A.integrable_levels ht (lam s*z.1) z.2) ?_).trans_eq (by ring)
  intro y hy
  rw [← first_mode]
  exact hm _ (supported A hy)

end GsqgSingular.OldField
end
