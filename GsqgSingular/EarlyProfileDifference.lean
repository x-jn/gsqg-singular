/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfilePassive

@[expose] public section

/-!
# The equation for the difference and its common compact support

The horizontal cutoff is used only on the perturbation velocity. The
background can extend indefinitely in the horizontal direction. Compactness
follows by taking the continuous image of a rectangle and two copies of the
time interval under the full two-time flow.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

namespace GsqgSingular.EarlyProfile
open TorusFlow (Trajectory)

variable {S t : ℝ} {b v F Y : Velocity} {u W Wb : Path} {X : ℝ → Point}
  {n : ℕ} {K : ℝ≥0} {ν ξ : ℝ → ℝ} {k : Point → Point}

theorem Spatial.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → Point → E} (hf : Spatial S n f) (hg : Spatial S n g) :
    Spatial S n (f - g) := by
  apply spatial_iff.mpr
  exact ((spatial_iff.mp hf).prod (spatial_iff.mp hg)).post_smooth
    (g := fun z : E × E => z.1 - z.2) (contDiff_fst.sub contDiff_snd)

theorem Spatial.material (hu : Spatial S (n+1) u) (hv : Spatial S n v) :
    Spatial S n (fun s x => -(fderiv ℝ (u s) x (v s x))) := by
  apply spatial_iff.mpr
  exact ((spatial_iff.mp hu.deriv).prod (spatial_iff.mp hv)).post_smooth
    (g := fun z : (Point →L[ℝ] ℝ) × Point => -(z.1 z.2)) (contDiff_fst.clm_apply contDiff_snd).neg

theorem Spatial.source (hu : Spatial S (n+1) u) (hv : Spatial S n v)
    (hb : Spatial S (n+1) Wb) (hF : Spatial S n F) :
    Spatial S n (EarlyProfile.source v F Wb u) := by
  refine (hu.material hv).sub ?_
  apply spatial_iff.mpr
  exact ((spatial_iff.mp hb.deriv).prod (spatial_iff.mp hF)).post_smooth
    (g := fun z : (Point →L[ℝ] ℝ) × Point => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

theorem Transport.difference (hw : Transport S v W) (hb : Transport S b Wb)
    (hW : Spatial S (n+1) W) (hWb : Spatial S (n+1) Wb)
    (he : ∀ s ∈ Icc 0 S, ∀ x, v s x = b s x + F s x) :
    Difference S v F Wb (W - Wb) := by
  intro s hs x
  have hw' := (hw s hs x).sub (hb s hs x)
  have he' : source v F Wb (W - Wb) s x =
      -(fderiv ℝ (W s) x (v s x)) - -(fderiv ℝ (Wb s) x (b s x)) := by
    have hsub (A B : Point →L[ℝ] ℝ) (y : Point) : (A - B) y = A y - B y := rfl
    simp only [source, Pi.sub_apply, fderiv_sub ((hW.1 s hs).differentiable (by simp) x)
      ((hWb.1 s hs).differentiable (by simp) x), hsub, he s hs x, map_add]
    abel
  rw [he']
  exact hw'

theorem Transport.perturbation (hw : Transport S (velocity (b + Y) ν ξ k Wb W) W)
    (hb : Transport S b Wb) (hW : Spatial S (n+1) W) (hWb : Spatial S (n+1) Wb) :
    Difference S (velocity (b + Y) ν ξ k Wb W) (forcing Y ν ξ k (W-Wb)) Wb (W-Wb) := by
  refine hw.difference hb hW hWb fun s _ x => ?_
  exact add_assoc _ _ _

theorem Difference.along (h : Difference S v F Wb u) (hu : Spatial S (n+1) u)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => u r (X r)) (-(fderiv ℝ (Wb t) (X t) (F t (X t)))) (Icc 0 S) t := by
  have hd := (spatial_increment hu hX ht).fun_add (h t ht (X t))
  have he : fderiv ℝ (u t) (X t) (v t (X t)) + source v F Wb u t (X t) =
      -(fderiv ℝ (Wb t) (X t) (F t (X t))) := by
    unfold source
    abel
  rw [he] at hd
  simpa only [sub_add_cancel] using! hd

/-- A nonzero value must reach the nonzero terminal trace or the nonzero
source at a time on the forward segment. -/
theorem Difference.reaches (h : Difference S v F Wb u) (hu : Spatial S (n+1) u)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) (hn : u t (X t) ≠ 0) :
    u S (X S) ≠ 0 ∨ ∃ r ∈ Icc t S, fderiv ℝ (Wb r) (X r) (F r (X r)) ≠ 0 := by
  by_contra! hzero
  have hs : Icc t S ⊆ Icc (0:ℝ) S := Icc_subset_Icc_left ht.1
  have hd (r : ℝ) (hr : r ∈ Icc t S) :
      HasDerivWithinAt (fun s => u s (X s)) 0 (Icc t S) r := by
    have hh := (h.along hu hX (hs hr)).mono hs
    rwa [hzero.2 r hr, neg_zero] at hh
  have he := (convex_Icc t S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => u r (X r)) (f' := fun _ => (0 : ℝ))
    (C := 0) hd (by simp) (right_mem_Icc.mpr ht.2) (left_mem_Icc.mpr ht.2)
  exact hn (by simpa [hzero.1] using he)

/-- Compactness uniform in time at fixed scales, without using any
smallness of the regularization radius or time integral. -/
theorem Difference.compactSlab (h : Difference S v F Wb u) (hu : Spatial S (n+1) u)
    (hv : Drift S K v) {C : Set Point} (hc : IsCompact C)
    (hterm : Function.support (u S) ⊆ C)
    (hsrc : ∀ s ∈ Icc 0 S, ∀ x, fderiv ℝ (Wb s) x (F s x) ≠ 0 → x ∈ C) :
    CompactSlab S u := by
  let G : (Icc 0 S × Icc 0 S) × Point → Point := fun z => hv.path z.1.1 z.2 z.1.2
  let D := (univ : Set (Icc 0 S × Icc 0 S)) ×ˢ C
  have hd : IsCompact D := isCompact_univ.prod hc
  refine ⟨G '' D, hd.image hv.path_continuous, ?_⟩
  intro t ht x hx
  let a : Icc 0 S := ⟨t,ht⟩
  have hnt : u t (hv.path a x t) ≠ 0 := by
    change u t (hv.path a x a) ≠ 0
    rw [hv.path_start]
    exact hx
  have hm (s : Icc 0 S) (hs : hv.path a x s ∈ C) : x ∈ G '' D :=
    ⟨((s,a),hv.path a x s),⟨trivial,hs⟩,(hv.path_trans a s a x).trans (hv.path_start a x)⟩
  rcases h.reaches hu (hv.path_solves a x) ht hnt with hT | ⟨r,hr,hn⟩
  · exact hm ⟨S,right_mem_Icc.mpr (ht.1.trans ht.2)⟩ (hterm hT)
  · have hr' : r ∈ Icc 0 S := ⟨ht.1.trans hr.1,hr.2⟩
    exact hm ⟨r,hr'⟩ (hsrc r hr' _ hn)

/-- Only the horizontal support of the young field and cutoff, and the
vertical support of the background, enter this rectangle argument. -/
theorem Difference.compactSlab_forcing (h : Difference S v (forcing Y ν ξ k u) Wb u)
    (hu : Spatial S (n+1) u) (hv : Drift S K v) {R H : ℝ}
    (hterm : Function.support (u S) ⊆ Icc (-R) R ×ˢ Icc (-H) H)
    (hY : ∀ s ∈ Icc 0 S, ∀ x, R < |x.1| → Y s x = 0)
    (hξ : ∀ r, R < |r| → ξ r = 0)
    (hb : ∀ s ∈ Icc 0 S, ∀ x, H < |x.2| → Wb s x = 0) :
    CompactSlab S u := by
  refine h.compactSlab hu hv (isCompact_Icc.prod isCompact_Icc) hterm ?_
  intro s hs x hn
  constructor
  · apply abs_le.mp
    by_contra! hx
    exact hn (by simp [forcing, hY s hs x hx, hξ _ hx])
  · have hsupport : Function.support (Wb s) ⊆ {x : Point | |x.2| ≤ H} := by
      intro y hy
      exact le_of_not_gt fun hlt => hy (hb s hs y hlt)
    have hd : x ∈ Function.support (fderiv ℝ (Wb s)) := by
      intro hz
      exact hn (by rw [hz]; rfl)
    exact abs_le.mp (closure_minimal hsupport
      (isClosed_le continuous_snd.abs continuous_const) (support_fderiv_subset ℝ hd))

end GsqgSingular.EarlyProfile

