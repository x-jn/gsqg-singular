/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileSupport
public import GsqgSingular.EarlyProfileCutoff

@[expose] public section

/-!
# First contact with the source region

The horizontal speed needs control only on the support of the difference,
exactly the region used by the weighted energy argument. Outside the
horizontal cutoff the source vanishes, so the difference is constant on
a characteristic up to its first entrance into the source region.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open TorusFlow (Trajectory)

variable {S t R L B : ℝ} {w ν ξ χ : ℝ → ℝ} {k : Point → Point} {v Y : Velocity}
  {X : ℝ → Point} {W Wb u : Path} {n : ℕ} {K : ℝ≥0}

theorem Difference.first_contact (h : Difference S v (forcing Y ν ξ k u) Wb u)
    (hu : Spatial S (n+1) u) (hX : Trajectory S v X) (ht : t ∈ Icc 0 S)
    (hterm : ∀ x, R < |x.1| → u S x = 0)
    (hY : ∀ s ∈ Icc 0 S, ∀ x, R < |x.1| → Y s x = 0)
    (hξ : ∀ x, R < |x| → ξ x = 0)
    (hn : u t (X t) ≠ 0) :
    ∃ r ∈ Icc t S, |(X r).1| ≤ R ∧ ∀ s ∈ Icc t r, u s (X s) = u t (X t) := by
  let D := {r ∈ Icc t S | |(X r).1| ≤ R}
  have hsub : Icc t S ⊆ Icc 0 S := Icc_subset_Icc_left ht.1
  have hc : ContinuousOn X (Icc t S) := (HasDerivWithinAt.continuousOn hX).mono hsub
  have hclosed : IsClosed D := isClosed_Icc.isClosed_le hc.fst.abs continuousOn_const
  have hcompact : IsCompact D := isCompact_Icc.of_isClosed_subset hclosed (fun _ hz => hz.1)
  have hne : D.Nonempty := by
    rcases h.reaches hu hX ht hn with hs|⟨r,hr,hs⟩
    · exact ⟨S,right_mem_Icc.mpr ht.2,le_of_not_gt fun hh => hs (hterm _ hh)⟩
    · refine ⟨r,hr,le_of_not_gt fun hh => hs ?_⟩
      simp [forcing,hY r (hsub hr) _ hh, hξ _ hh]
  obtain ⟨r,hr,hmin⟩ := hcompact.exists_isLeast hne
  refine ⟨r,hr.1,hr.2,?_⟩
  rcases hr.1.1.eq_or_lt with he|hlt
  · subst r
    simp
  have he : EqOn (fun s => u s (X s)) (fun _ => u t (X t)) (Ico t r) := by
    intro s hs
    have hts : Icc t s ⊆ Icc t S := Icc_subset_Icc_right (hs.2.le.trans hr.1.2)
    have hd (q : ℝ) (hq : q ∈ Icc t s) :
        HasDerivWithinAt (fun p => u p (X p)) 0 (Icc t s) q := by
      have hq' := hsub (hts hq)
      have hqR : R < |(X q).1| := lt_of_not_ge fun hqR =>
        (not_le_of_gt (hq.2.trans_lt hs.2)) (hmin ⟨hts hq,hqR⟩)
      have hi := (h.along hu hX hq').mono (hts.trans hsub)
      simpa only [forcing,hY q hq' _ hqR,hξ _ hqR,mul_zero,
        zero_smul,add_zero,map_zero,neg_zero] using hi
    have hi := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q => u q (X q)) (f' := fun _ => (0:ℝ)) (C := 0) hd (by simp)
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    simpa [sub_eq_zero] using hi
  have hcont : ContinuousOn (fun s => u s (X s)) (Icc t S) :=
    hu.continuousOn.comp (continuousOn_id.prodMk hc) (fun _ hs => ⟨hsub hs,trivial⟩)
  exact fun _ hs => he.of_subset_closure (hcont.mono (Icc_subset_Icc_right hr.1.2))
    continuousOn_const Ico_subset_Icc_self (by rw [closure_Ico hlt.ne]) hs


theorem Difference.support_speed (h : Difference S v (forcing Y ν ξ k u) Wb u)
    (hu : Spatial S (n+1) u) (hv : Drift S K v) (ht : t ∈ Icc 0 S)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hw : ∀ s ∈ Icc 0 S, 0 < w s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt w (-(2 * χ s) * w s) (Icc 0 S) s)
    (hratio : ∀ s ∈ Icc t S, w s ≤ w t * L)
    (hb : ∀ s ∈ Icc t S, ∀ x ∈ tsupport (u s), |(v s x).1 - 2 * χ s * x.1| ≤ B)
    (hterm : ∀ x, R < |x.1| → u S x = 0)
    (hY : ∀ s ∈ Icc 0 S, ∀ x, R < |x.1| → Y s x = 0)
    (hξ : ∀ x, R < |x| → ξ x = 0)
    {x : Point} (hx : u t x ≠ 0) : |x.1| ≤ L * (R + S * B) := by
  let p : Icc 0 S := ⟨t,ht⟩
  let X := hv.path p x
  have hX : Trajectory S v X := hv.path_solves p x
  have hi : X t = x := hv.path_start p x
  have hn : u t (X t) ≠ 0 := by rw [hi]; exact hx
  obtain ⟨r,hr,hr',hc⟩ := h.first_contact hu hX ht hterm hY hξ hn
  have hsub : Icc 0 r ⊆ Icc 0 S := Icc_subset_Icc_right hr.2
  have hsub' : Icc t r ⊆ Icc t S := Icc_subset_Icc_right hr.2
  have hX' : Trajectory r v X := fun s hs => (hX s (hsub hs)).mono hsub
  rw [← hi]
  refine le_trans (horizontal_displacement hX' ⟨ht.1,hr.1⟩ (right_mem_Icc.mpr hr.1)
    hL hB hr' (fun s hs => hw s (hsub hs)) (fun s hs => (hd s (hsub hs)).mono hsub)
    (fun s hs => hratio s (hsub' hs)) ?_) ?_
  · intro s hs
    apply hb _ (hsub' hs)
    apply subset_closure
    change u s (X s) ≠ 0
    rw [hc _ hs]
    exact hn
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.2 hB)) hL

variable {η Q l Rout : ℝ}

theorem Transport.margins (h : Transport S v W) (hw : Spatial S (n+1) W)
    (hv : Drift S K v) (ht : t ∈ Icc 0 S) (hη : 0 ≤ η) (he : η*S ≤ 1/100)
    (hg1 : ∀ x, |x.2| ≤ 86/100 → W S x = 1)
    (hg0 : ∀ x, 114/100 ≤ |x.2| → W S x = 0)
    (hb : ∀ s ∈ Icc t S, ∀ x, |(v s x).2| ≤ η) :
    Margins (W t) := by
  have hS := ht.1.trans ht.2
  have heq : W t = hv.pull hS (W S) t := by
    funext x
    rw [hv.pull_apply hS (W S) ht]
    let p : Icc 0 S := ⟨t,ht⟩
    have hi : hv.path p x t = x := hv.path_start p x
    have he' := h.constant_path hw (hv.path_solves p x) ht (right_mem_Icc.mpr hS)
    rw [hi] at he'
    exact he'
  rw [heq]
  exact hv.pull_margins hS hg1 hg0 ht hη he hb

theorem support_budget (hl : 0 < l) (hRout : 0 ≤ Rout)
    (hR : R = Rout/(100*l^2)) (h : l^2*S*Q^4 ≤ Rout/4) :
    l^2 * (2*R + S*Q^4) ≤ Rout/2 := by
  have hi : l^2*(2*R) = Rout/50 := by rw [hR]; field_simp; ring
  linarith only [hi,h,hRout]

/-- The geometric conclusion of ep:uout with precisely the horizontal
speed estimate on the support supplied by the energy bootstrap. -/
theorem Difference.uout (h : Difference S v (forcing Y ν (cutoff R) k (W-Wb)) Wb (W-Wb))
    (hu : Spatial S (n+1) (W-Wb)) (hv : Drift S K v)
    (ht : t ∈ Icc 0 S) (hR : 0 < R)
    (hm : Margins (W t)) (hm' : Margins (Wb t))
    (hw : ∀ s ∈ Icc 0 S, 0 < w s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt w (-(2 * χ s) * w s) (Icc 0 S) s)
    (hratio : ∀ s ∈ Icc t S, w s ≤ w t * l^2)
    (hb : ∀ s ∈ Icc t S, ∀ x ∈ tsupport ((W-Wb) s), |(v s x).1 - 2 * χ s * x.1| ≤ Q^4)
    (hterm : ∀ x, 2*R < |x.1| → W S x = Wb S x)
    (hY : ∀ s ∈ Icc 0 S, ∀ x, 2*R < |x.1| → Y s x = 0)
    (hbudget : l^2 * (2*R + S*Q^4) ≤ Rout/2) :
    tsupport ((W-Wb) t) ⊆
      {x : Point | |x.1| ≤ Rout/2 ∧ 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100} := by
  refine support_of_margins hm hm' fun x hx _ => ?_
  refine le_trans (h.support_speed hu hv ht (sq_nonneg l) (by positivity) hw hd hratio hb
    ?_ hY (fun _ hh => cutoff_zero hR hh.le) hx) hbudget
  intro x hx
  exact sub_eq_zero.mpr (hterm x hx)

end GsqgSingular.EarlyProfile
