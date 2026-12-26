/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRowOrder

@[expose] public section

/-!
# Uniform sign of the normalized upper-strip eigenfunction

Instead of perturbing the normalized phase pair in a supremum norm,
we remove one constant row and use the extrema of the two equations.
The odd component is estimated at its natural scale μ.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Bump density)

variable {α R ε k L μ : ℝ} {φ f g : ℝ → ℝ} {x y : Space (density φ)}

theorem strip_couple {X Y u v m : ℝ} (hμ : 0 < μ) (hu : 0 < u) (hv : 0 < v)
    (hX : 0 ≤ X) (h₁ : u*Y ≤ μ*X) (h₂ : v*X ≤ m+μ*Y)
    (hs : 4*μ^2 ≤ u*v) :
    X ≤ 2*m/v ∧ Y ≤ μ*(2*m/v/u) ∧ μ*Y ≤ m/2 := by
  have ht : μ*Y ≤ v*X/4 := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [mul_le_mul_of_nonneg_left h₁ hμ.le,mul_le_mul_of_nonneg_right hs hX]
  have hx : X ≤ 2*m/v := by rw [le_div_iff₀ hv]; linarith only [h₂,ht,mul_nonneg hv.le hX]
  refine ⟨hx,?_,by linarith only [h₂,ht,mul_nonneg hv.le hX]⟩
  rw [← mul_div_assoc,le_div_iff₀ hu,mul_comm Y]
  exact h₁.trans (mul_le_mul_of_nonneg_left hx hμ.le)

theorem upper_bounds (s : Scales (α-1) R ε) (p : Bump ε φ)
    (H : DirectPeriodic α L k μ x y)
    (hU : Continuous (periodicU (density φ) (α-1) L))
    (hf : Continuous f) (hg : Continuous g) (hx : x =ᵐ[density φ] f) (hy : y =ᵐ[density φ] g)
    (hm : Band.mean (density φ) x = 1)
    {u v m C : ℝ} (hμ : 0 < μ) (hu : 0 < u) (hv : 0 < v) (hc : 0 < C) (hp : 0 < m)
    (hs : 4*μ^2 ≤ u*v)
    (h₀ : RowGap (density φ) α L k 0 0 u C)
    (h₂ : RowGap (density φ) α L k 2 m v C) :
    ∀ z ∈ Band.I ε, m/2/C ≤ f z ∧ |f z| ≤ 2*m/v ∧ |g z| ≤ μ*(2*m/v/u) := by
  let _ := p.probability
  have hi : (Band.I ε).Nonempty :=
    ⟨1,⟨by linarith [s.pos],by linarith [s.pos]⟩⟩
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn hi hf.abs.continuousOn
  obtain ⟨w,hw,hw'⟩ := isCompact_Icc.exists_isMaxOn hi hg.abs.continuousOn
  let X := |f t|
  let Y := |g w|
  have hX : 0 ≤ X := abs_nonneg _
  have hY : 0 ≤ Y := abs_nonneg _
  have hxf : ∀ᵐ z ∂density φ, |x z| ≤ X := by
    filter_upwards [p.profile.strip,hx] with z hz he
    rw [he]
    exact ht' hz
  have hyg : ∀ᵐ z ∂density φ, |y z| ≤ Y := by
    filter_upwards [p.profile.strip,hy] with z hz he
    rw [he]
    exact hw' hz
  have h₁ : u*Y ≤ μ*X := by
    refine strip_maximum s p hg hU hw rfl ?_
    have he := h₀.abs_action s p.profile hY hyg (H.mono fun _ hh => hh.1)
    filter_upwards [he,H,hy,hxf] with z hz h hy' hx'
    rw [zero_mul,sub_zero] at hz
    rw [← hy',sub_eq_iff_eq_add.mp h.2.2.1,add_comm]
    refine (abs_add_le _ _).trans (add_le_add hz ?_)
    rw [abs_mul,abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hx' hμ.le
  have h₂' : v*X ≤ m + μ*Y := by
    refine strip_maximum s p hf hU ht rfl ?_
    have he := h₂.abs_action s p.profile hX hxf (H.mono fun _ hh => hh.2.1)
    filter_upwards [he,H,hx,hyg] with z hz h hx' hy'
    rw [hm,mul_one] at hz
    rw [← hx',sub_eq_iff_eq_add.mp h.2.2.2,add_comm,← add_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hh := abs_sub_le (periodicT α L k 2 x z) m 0
      rw [sub_zero,sub_zero,abs_of_pos hp] at hh
      exact hh.trans (add_le_add hz le_rfl)
    rw [abs_mul,abs_neg,abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hy' hμ.le
  obtain ⟨h₃,h₄,h₅⟩ := strip_couple hμ hu hv hX h₁ h₂' hs
  obtain ⟨l,hl,hl'⟩ := isCompact_Icc.exists_isMinOn hi hf.continuousOn
  have hlx : ∀ᵐ z ∂density φ, f l ≤ x z := by
    filter_upwards [p.profile.strip,hx] with z hz he
    rw [he]
    exact hl' hz
  have hmin : m/2 ≤ (if 0 ≤ f l then C else v) * f l := by
    refine strip_minimum s p hf hU hl rfl ?_
    have he := h₂.min_action s p.profile hlx (H.mono fun _ hh => hh.2.1)
    filter_upwards [he,H,hx,hyg] with z hz h hx' hy'
    rw [hm,mul_one] at hz
    rw [← hx']
    linarith only [hz,h.2.2.2,h₅,mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hy') hμ.le]
  have hpos : 0 ≤ f l := by
    by_contra! h
    rw [ite_eq_right (not_le.mpr h)] at hmin
    exact (not_le.mpr (mul_neg_of_pos_of_neg hv h)) ((half_pos hp).le.trans hmin)
  rw [ite_eq_left hpos,mul_comm] at hmin
  intro z hz
  exact ⟨((div_le_iff₀ hc).mpr hmin).trans (hl' hz),
    (show |f z| ≤ X from ht' hz).trans h₃,(show |g z| ≤ Y from hw' hz).trans h₄⟩

end GsqgSingular.Riesz
