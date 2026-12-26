module

public import GsqgSingular.PropagatorEarlyJet
public import GsqgSingular.PropagatorWeightScale

@[expose] public section

/-! # Joining the jet estimates in ev:lj

The initial interval can reduce to one point on the periodic first
strip. On the moving strips the full common time horizon is included,
using the constant extension before the starting time of the equation.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : ℝ → E →L[ℝ] E} {F X : ℝ → E} {x : E}
    {a u s t k m W C β δ μ η V Z D₀ : ℝ} {J w ρ : ℝ → ℝ}

/-- A weighted time supremum, possibly with a jump in the denominator. -/
def jetSup (u : ℝ) (ρ w : ℝ → ℝ) (k W : ℝ) (J : ℝ → ℝ) : ℝ :=
  sSup ((fun t => Real.exp (ρ t * k) * W * J t / w t) '' Icc u 0)

theorem jetSup_bounds {B : ℝ} (hu : u ≤ 0) (hW : 0 ≤ W) (hJ : 0 ≤ J 0)
    (hw : ∀ t ∈ Icc u 0, 0 < w t)
    (hb : ∀ t ∈ Icc u 0, Real.exp (ρ t * k) * W * J t ≤ B * w t) :
    0 ≤ jetSup u ρ w k W J ∧ jetSup u ρ w k W J ≤ B := by
  let g t := Real.exp (ρ t * k) * W * J t / w t
  have hbound : ∀ z ∈ g '' Icc u 0, z ≤ B := by
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (hw t ht)).mpr (hb t ht)
  have hm : g 0 ∈ g '' Icc u 0 := mem_image_of_mem _ (right_mem_Icc.mpr hu)
  have h₀ : 0 ≤ g 0 := div_nonneg (by positivity) (hw 0 (right_mem_Icc.mpr hu)).le
  exact ⟨h₀.trans (le_csSup ⟨B,hbound⟩ hm),csSup_le ⟨_,hm⟩ hbound⟩

/-- The denominator only needs to be positive and nondecreasing.
Continuity of the numerator gives boundedness before taking the supremum. -/
theorem le_jetSup (ht : t ∈ Icc u 0) (hw : MonotoneOn w (Icc u 0)) (hwu : 0 < w u)
    (hc : ContinuousOn ρ (Icc u 0)) (hj : ContinuousOn J (Icc u 0))
    (hW : 0 ≤ W) (hJ : ∀ r ∈ Icc u 0, 0 ≤ J r) (k : ℝ) :
    Real.exp (ρ t * k) * W * J t ≤ jetSup u ρ w k W J * w t := by
  let g r := Real.exp (ρ r * k) * W * J r
  have hu := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hwt (r : ℝ) (hr : r ∈ Icc u 0) := hwu.trans_le (hw hu hr (show u ≤ r from hr.1))
  have hg : ContinuousOn g (Icc u 0) :=
    (((hc.mul continuousOn_const).rexp).mul continuousOn_const).mul hj
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hg
  rw [← div_le_iff₀ (hwt t ht)]
  unfold jetSup
  apply le_csSup _ (mem_image_of_mem _ ht)
  refine ⟨g v / w u,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact div_le_div₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le hW) (hJ v hv))
    (hmax hr) hwu (hw hu hr hr.1)

omit [NormedSpace ℝ E] in
theorem le_vSup {M : ℕ} (ht : t ∈ Icc u 0) (hw : MonotoneOn w (Icc u 0)) (hwu : 0 < w u)
    (hc : ContinuousOn ρ (Icc u 0)) (hx : ContinuousOn X (Icc u 0)) (k : ℝ) :
    Real.exp (ρ t * k) * vFactor M k * ‖X t‖ ≤ vSup u ρ w M k X * w t :=
  le_jetSup ht hw hwu hc hx.norm (vFactor_nonneg M k) (fun _ _ => norm_nonneg _) k

/-- From the numerator bound on the early window, including the
extension, and the derivative control on the late window, recover the
full weighted jet bound on [u,0]. For the first strip take u = a = s. -/
theorem ev_lj (D : Y → E →L[ℝ] H)
    (hX : Solves A F a 0 a x X) (hu : u ≤ a) (hs : s ∈ Icc a 0)
    (hk : 0 ≤ k) (hm : 0 < m) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hμ : 0 ≤ μ) (hη₀ : 0 ≤ η) (hη : η ≤ μ * δ)
    (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hD : 0 ≤ D₀)
    (hw : MonotoneOn w (Icc s 0)) (hw₀ : ∀ r ∈ Icc u 0, 0 < w r)
    (hc : ContinuousOn ρ (Icc s 0))
    (hρ : ∀ v ∈ Icc s 0, ∀ r ∈ Icc s v, m * (v-r) ≤ ρ r - ρ v)
    (hj : ContinuousOn J (Icc s 0))
    (hJ : ∀ r ∈ Icc s 0, IsGreatest (range (fun y => ‖D y (X r)‖)) (J r))
    (hi : ∀ r ∈ Icc u s, Real.exp (ρ r*k) * W * J (max a r) ≤ (μ/4 * V + Z) * w r)
    (hsmall : C * (1/m) * δ^β ≤ 1/4)
    (h : ∀ y, ∀ᵐ r ∂volume.restrict (Icc s 0), ∃ z, ⟪D y (X r),z⟫ = 0 ∧
      Real.exp (ρ r*k) * W * ‖D y (A r (X r) + F r) - z‖ ≤
        (C * δ^β * (Real.exp (ρ r*k) * W * J r) +
          C * (D₀ + δ^(β-1) * η * V) * w r) * k) :
    let U := jetSup u ρ w k W (fun r => J (max a r))
    0 ≤ U ∧ U ≤ μ * V + 2 * (C * (1/m)) * D₀ + 2 * Z := by
  have hus := hu.trans hs.1
  obtain ⟨y,hy⟩ := (hJ 0 (right_mem_Icc.mpr hs.2)).1
  have h₀ : 0 ≤ J (max a 0) := by
    rw [max_eq_right (hs.1.trans hs.2),← hy]
    exact norm_nonneg _
  refine jetSup_bounds (hus.trans hs.2) hW h₀ hw₀ ?_
  intro r hr
  rcases le_total r s with hl | hl
  · have hle : μ/4 * V + Z ≤ μ * V + 2 * (C * (1/m)) * D₀ + 2 * Z := by
      linarith only [mul_nonneg hμ hV,hZ,show 0 ≤ C * (1/m) * D₀ by positivity]
    exact (hi r ⟨hr.1,hl⟩).trans (mul_le_mul_of_nonneg_right hle (hw₀ r hr).le)
  rw [max_eq_right (hs.1.trans hl)]
  have hsub : Icc s r ⊆ Icc s 0 := Icc_subset_Icc_right hr.2
  have his := hi s (right_mem_Icc.mpr hus)
  rw [max_eq_right hs.1] at his
  exact ev_lj_window D hX hs ⟨hl,hr.2⟩ hk hm hW hC hδ hμ hη₀ hη hV hZ hD
    (hw.mono hsub) (hw₀ r hr).le (hc.mono hsub) (fun v hv => hρ v (hsub hv))
    (hj.mono hsub) (fun v hv => hJ v (hsub hv)) his hsmall
    (fun y => ae_restrict_of_ae_restrict_of_subset hsub (h y))

end GsqgSingular.Propagator
