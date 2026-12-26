/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMixedCut

@[expose] public section

/-!
# Mixed derivative estimate for the periodic potential error

Here (st:perdiff) is derived by summing the other lattice images. The
horizontal order is fixed before choosing a constant. The vertical
order and the period are universally quantified after that choice.
-/

noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α δ L r v : ℝ} {ρ : ℝ → ℝ}

/-- First differentiate j times in the vertical argument, then i times
in the horizontal argument. -/
def mixedDeriv (i j : ℕ) (F : ℝ → ℝ → ℝ) (r v : ℝ) : ℝ :=
  iteratedDeriv i (fun x => iteratedDeriv j (F x) v) r

theorem missing_smooth (hs : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (missing ρ) := by
  unfold missing
  fun_prop

private def scaledMixed (α δ : ℝ) (ρ : ℝ → ℝ) (i j : ℕ) (r v : ℝ) : ℝ :=
  δ^(α+i+j) * unitMixed α (missing ρ) i j (δ*r) (δ*v)

private theorem scaledMixed_zero (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hr : δ*r ∈ margin) (hv : |v| < L/16) :
    cutError α L δ ρ r v = scaledMixed α δ ρ 0 0 r v := by
  have he : missing ρ (δ*r) = 1-ρ (r/(L/8)) := by
    unfold missing
    rw [show 4*(δ*r)/π = r/(L/8) by
      rw [(eq_div_iff hL.ne').mpr hper]
      field_simp
      ring]
  rw [scaledMixed,unitMixed_zero ha hb _ hr (margin_cell (vregion hδ hper hv).le),he,
    cutError_eq α hδ hL hρ r hv,Nat.cast_zero,add_zero,add_zero]

private theorem scaledMixed_vertical (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hr : δ*r ∈ margin) (hv : δ*v ∈ margin) (j : ℕ) :
    HasDerivAt (scaledMixed α δ ρ 0 j r) (scaledMixed α δ ρ 0 (j+1) r v) v := by
  have hd := unitMixed_vertical ha hb (missing_vanishes hρ) hr hv j
  have he := (hd.comp v ((hasDerivAt_id' v).const_mul δ)).const_mul (δ^(α+(0:ℕ)+j))
  rw [mul_one] at he
  unfold scaledMixed
  convert he using 1
  · rfl
  rw [Nat.cast_add,Nat.cast_one,← add_assoc,rpow_add_one hδ.ne']
  ring

private theorem scaledMixed_horizontal (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hs : ContDiff ℝ ∞ ρ)
    (hr : δ*r ∈ margin) (hv : δ*v ∈ margin) (i j : ℕ) :
    HasDerivAt (fun x => scaledMixed α δ ρ i j x v) (scaledMixed α δ ρ (i+1) j r v) r := by
  have hd := unitMixed_horizontal ha hb (missing_smooth hs) (missing_vanishes hρ) hr hv i j
  have he := (hd.comp r ((hasDerivAt_id' r).const_mul δ)).const_mul (δ^(α+i+j))
  rw [mul_one] at he
  unfold scaledMixed
  convert he using 1
  · rfl
  rw [Nat.cast_add,Nat.cast_one,show α+((i:ℝ)+1)+j=α+i+j+1 by ring,rpow_add_one hδ.ne']
  ring

private theorem scaledMixed_v_eq (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hr : δ*r ∈ margin) (j : ℕ) (hv : |v| < L/16) :
    iteratedDeriv j (cutError α L δ ρ r) v = scaledMixed α δ ρ 0 j r v := by
  induction j generalizing v with
  | zero =>
    rw [iteratedDeriv_zero]
    exact scaledMixed_zero ha hb hδ hL hper hρ hr hv
  | succ j ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (scaledMixed_vertical ha hb hδ hρ hr (margin_cell (vregion hδ hper hv).le) j).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with t ht
    exact ih ht

private theorem scaledMixed_eq (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hs : ContDiff ℝ ∞ ρ)
    (i j : ℕ) (hr : δ*r ∈ margin) (hv : |v| < L/16) :
    mixedDeriv i j (cutError α L δ ρ) r v = scaledMixed α δ ρ i j r v := by
  induction i generalizing r with
  | zero =>
    rw [mixedDeriv,iteratedDeriv_zero]
    exact scaledMixed_v_eq ha hb hδ hL hper hρ hr j hv
  | succ i ih =>
    rw [mixedDeriv,iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (scaledMixed_horizontal ha hb hδ hρ hs hr
      (margin_cell (vregion hδ hper hv).le) i j).congr_of_eventuallyEq
    have hc : ContinuousAt (fun x : ℝ => δ*x) r := by fun_prop
    filter_upwards [hc.eventually (margin_open.eventually_mem hr)] with t ht
    exact ih ht

/-- Genuine horizontal differentiability also holds at the two
endpoints of the closed fundamental interval. -/
theorem mixed_cutError_hasDerivAt (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hs : ContDiff ℝ ∞ ρ)
    (hr : |r| ≤ L/2) (hv : |v| < L/16) (i j : ℕ) :
    HasDerivAt (fun x => mixedDeriv i j (cutError α L δ ρ) x v)
      (mixedDeriv (i+1) j (cutError α L δ ρ) r v) r := by
  have hr' := margin_cell (hregion hδ hper hr)
  rw [scaledMixed_eq ha hb hδ hL hper hρ hs (i+1) j hr' hv]
  apply (scaledMixed_horizontal ha hb hδ hρ hs hr'
    (margin_cell (vregion hδ hper hv).le) i j).congr_of_eventuallyEq
  have hc : ContinuousAt (fun x : ℝ => δ*x) r := by fun_prop
  filter_upwards [hc.eventually (margin_open.eventually_mem hr')] with t ht
  exact scaledMixed_eq ha hb hδ hL hper hρ hs i j ht hv

theorem mixed_cutError_bound_delta (ha : 1 < α) (hb : α < 2)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hs : ContDiff ℝ ∞ ρ) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L δ r v : ℝ}, 0 < L → 0 < δ → δ*L = 2*π →
      |r| ≤ L/2 → |v| < L/16 → ∀ j : ℕ,
      |mixedDeriv i j (cutError α L δ ρ) r v| ≤ C * 24^j * j.factorial * δ^(α+i+j) := by
  obtain ⟨C,hC,hbnd⟩ := unitMixed_bound ha hb (missing_smooth hs) (missing_vanishes hρ) i
  refine ⟨C,hC,?_⟩
  intro L δ r v hL hδ hper hr hv j
  have hx := hregion hδ hper hr
  have hy := vregion hδ hper hv
  rw [scaledMixed_eq ha hb hδ hL hper hρ hs i j (margin_cell hx) hv,
    scaledMixed,abs_mul,abs_of_pos (rpow_pos_of_pos hδ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hbnd j _ _ hx hy) (by positivity)

/-- The bound (st:perdiff) with Cᵢ chosen before the scale and vertical
order. The same constant works at every point of the closed window. -/
theorem mixed_cutError_bound (ha : 1 < α) (hb : α < 2)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hs : ContDiff ℝ ∞ ρ) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L δ r v : ℝ}, 64 < L → 0 < δ → δ*L = 2*π →
      |r| ≤ L/2 → |v| ≤ 4 → ∀ j : ℕ,
      |mixedDeriv i j (cutError α L δ ρ) r v| ≤
        C * (48*π)^j * j.factorial * L^(-α-i-j) := by
  obtain ⟨C,hC,hbnd⟩ := mixed_cutError_bound_delta ha hb hρ hs i
  refine ⟨C * (2*π)^(α+i),by positivity,?_⟩
  intro L δ r v hL hδ hper hr hv j
  have hl : 0 < L := by linarith
  apply le_trans (hbnd hl hδ hper hr (v:=v) (by linarith) j)
  rw [(eq_div_iff hl.ne').mpr hper,div_rpow two_pi_pos.le hl.le,
    rpow_add two_pi_pos (α+i) (j:ℝ),rpow_natCast,
    show -α-i-j = -(α+i+j) by ring,rpow_neg hl.le,
    show (48*π)^j = (2*π)^j*24^j by rw [← mul_pow]; ring]
  exact le_of_eq (by ring)

end GsqgSingular.Riesz
