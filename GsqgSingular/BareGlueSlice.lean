/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueLocal

@[expose] public section

/-!
# Closed-piece time rate of the periodized correction

The derivative of the inverse chart is retained in physical space.
It cancels the derivative of the direct chart on the central copy.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open GlobalEnergy (shift_mem shifted)
open MovingFrame
open EarlyProfile (Spatial)
open BareTangent (fold fold_cell fold_periodic)

variable {S T t τ w R D : ℝ} {n : ℕ} {M : ℝ → Mat} {F : Frame S M}
variable {f p v r : Field} {B P V H : Path}

def patchRate (F : Frame S M) (w t : ℝ) (v r : Field) :=
  fold (pullRate (F.B w t) (inverseRate F w t) v r)

def slab (F : Frame S M) (w τ : ℝ) (B V : Path) : Path :=
  fun s => paste (F.δ w (s+τ)) (F.e (s+τ)) (B (s+τ)) (V s)

def slabRate (F : Frame S M) (w τ : ℝ) (P V H : Path) : Path :=
  fun s => P (s+τ) + patchRate F w (s+τ) (V s) (H s)

theorem Track.confined_rate (h : Track T n V H) (hT : 0 < T)
    (hv : ∀ s ∈ Icc 0 T, Confined R (V s)) (ht : t ∈ Icc 0 T) :
    Confined R (H t) := by
  intro x hx
  by_contra! hz
  exact hx (h.rate_zero hT ht (fun s hs =>
    not_ne_iff.mp fun hn => not_le.mpr hz (hv _ hs x hn)))

theorem Confined.fderiv_zero (hv : Confined R v) {x : Point} (hx : R < ‖x‖) :
    fderiv ℝ v x = 0 := by
  have hg : v =ᶠ[𝓝 x] (0 : Field) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact not_ne_iff.mp fun hn => not_le.mpr hy (hv y hn)
  rw [hg.fderiv_eq]
  simp

theorem pullRate_confined (hv : Confined R v) (hr : Confined R r)
    {L J : Mat} (x : Point) (hx : pullRate L J v r x ≠ 0) :
    ‖L x‖ ≤ R := by
  by_contra! hn
  have hz : r (L x) = 0 := not_ne_iff.mp fun h => not_le.mpr hn (hr _ h)
  exact hx (by rw [pullRate, hz, hv.fderiv_zero hn]; simp)

theorem pullRate_small (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hv : Confined R v) (hr : Confined R r) (hR : 2*F.δ w t*R < 1) :
    ∀ x, 1 ≤ ‖x‖ → pullRate (F.B w t) (inverseRate F w t) v r x = 0 := by
  intro x hx
  by_contra hn
  have hz := pullRate_confined hv hr x hn
  have hδ := F.δ_pos hw ht
  have hu := physical_norm hδ (F.unit _ ht) (F.B w t x)
  change ‖F.A w t (F.B w t x)‖ ≤ _ at hu
  rw [F.A_B hw ht] at hu
  exact not_le.mpr hR (hx.trans (hu.trans (mul_le_mul_of_nonneg_left hz (by positivity))))

theorem patchRate_center (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hv : Confined R v) (hr : Confined R r) (hR : 2*F.δ w t*R < 1)
    {x : Point} (hx : x ∈ cell) :
    patchRate F w t v r x = pullRate (F.B w t) (inverseRate F w t) v r x :=
  fold_cell (pullRate_small F hw ht hv hr hR)
    ((BareTangent.cell_norm hx).trans_lt (by linarith))

theorem patchRate_near (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hv : Confined R v) (hr : Confined R r) (hR : 2*F.δ w t*R < 1) :
    NearFrame (F.δ w t) (F.e t) R (patchRate F w t v r) := by
  intro x hx hn
  rw [patchRate_center F hw ht hv hr hR hx] at hn
  exact pullRate_confined hv hr x hn

theorem chart_three {δ : ℝ} (hR : 2*δ*R < 1) : 2*δ*(3*R) ≤ π := by
  linarith [Real.pi_gt_three]

theorem relevant_cell (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hR : 2*F.δ w t*R < 1) {z : Point} (hz : ‖z‖ ≤ 3*R) : F.A w t z ∈ cell :=
  physical_cell (F.δ_pos hw ht) (F.unit _ ht) (chart_three hR) (box_norm hz)

theorem paste_pull (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hv : Confined R v) (hR : 2*F.δ w t*R < 1)
    {z : Point} (hz : ‖z‖ ≤ 3*R) (f : Field) :
    paste (F.δ w t) (F.e t) f v (F.A w t z) = f (F.A w t z) + v z :=
  congrArg (fun a => f (F.A w t z) + a)
    (hv.frame (F.δ_pos hw ht) (F.unit _ ht) hR
      (relevant_cell F hw ht hR hz)).eq_of_nhds

theorem patch_cancellation (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hv : Confined R v) (hr : Confined R r) (hR : 2*F.δ w t*R < 1)
    (hc : ContDiff ℝ 1 v) {z : Point} (hz : ‖z‖ ≤ 3*R) :
    pullRate (F.A w t) (F.dA w t) (place (F.δ w t) (F.e t) v)
      (patchRate F w t v r) z = r z := by
  have hx := relevant_cell F hw ht hR hz
  have hl : place (F.δ w t) (F.e t) v =ᶠ[𝓝 (F.A w t z)] v ∘ F.B w t :=
    hv.center (F.δ_pos hw ht) (F.unit _ ht) hR hx
  rw [pullRate,patchRate_center F hw ht hv hr hR hx,pullRate,hl.fderiv_eq,
    fderiv_comp _ (hc.differentiable (by simp) _) (F.B w t).differentiableAt,
    (F.B w t).fderiv,ContinuousLinearMap.comp_apply]
  simp only [inverseRate,show ∀ (A : Mat) (x : Point), (-A) x = -(A x) from fun _ _ => rfl,ContinuousLinearMap.comp_apply,
    F.B_A hw ht,map_neg]
  ring

theorem paste_rate_pull (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hv : Confined R v) (hr : Confined R r) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 v) {z : Point} (hz : ‖z‖ ≤ 3*R)
    (p : Field) :
    pullRate (F.A w t) (F.dA w t) (paste (F.δ w t) (F.e t) f v)
      (p + patchRate F w t v r) z =
    pullRate (F.A w t) (F.dA w t) f p z + r z := by
  have hl : ContDiff ℝ 1 (place (F.δ w t) (F.e t) v) := by
    simpa using (hv.regular (F.δ_pos hw ht) (F.unit _ ht) hR
      (n := 1) (by simpa using hc)).1
  have h := patch_cancellation F hw ht hv hr hR hc hz
  unfold pullRate at h
  rw [pullRate,pullRate,paste,Pi.add_apply,
    fderiv_add (hf.differentiable (by simp) _) (hl.differentiable (by simp) _),
    dual_add,← h]
  ring

variable {L : ℝ}

theorem slab_track (F : Frame S M) (hM : ContinuousOn M (Icc 0 S))
    (hS : 0 < S) (hw : 0 < w) (hT : 0 < T) (hτ : 0 ≤ τ) (hL : L ≤ S) (hs : T+τ ≤ L)
    (hB : Track L n B P) (hv : Track T n V H)
    (hconf : ∀ s ∈ Icc 0 T, Confined R (V s))
    (hR : ∀ s ∈ Icc 0 T, 2*F.δ w (s+τ)*R < 1) :
    Track T n (slab F w τ B V) (slabRate F w τ P V H) := by
  have hb := hB.slide hτ hs
  have hh := (inverse_chart F hM hS hw).slide hτ (hs.trans hL)
  have hsmall : ∀ s ∈ Icc 0 T, ∀ x, 1 ≤ ‖x‖ → (V s ∘ F.B w (s+τ)) x = 0 :=
    fun s ht => (hconf s ht).vanish (F.δ_pos hw (shift_mem hτ (hs.trans hL) ht))
      (F.unit _ (shift_mem hτ (hs.trans hL) ht)) (hR s ht)
  exact hb.add ((hv.pull hh).folded hT hsmall)

theorem slab_spatial (F : Frame S M) (hw : 0 < w) (hτ : 0 ≤ τ)
    (hL : L ≤ S) (hs : T+τ ≤ L) (hB : Spatial L n B) (hv : Spatial T n V)
    (hconf : ∀ s ∈ Icc 0 T, Confined R (V s))
    (hR : ∀ s ∈ Icc 0 T, 2*F.δ w (s+τ)*R < 1) :
    Spatial T n (slab F w τ B V) := by
  have hc : ContinuousOn (F.B w) (Icc 0 S) := fun _ ht => (F.B_diff hw ht).continuousWithinAt
  have hi := hc.comp (continuousOn_id.add continuousOn_const) (shift_mem hτ (hs.trans hL))
  have hu := spatial_comp hv (spatial_linear hi n)
  refine (spatial_slide hB hτ hs).add (folded_spatial hu ?_)
  intro s ht
  have ht' := shift_mem hτ (hs.trans hL) ht
  exact (hconf s ht).vanish (F.δ_pos hw ht') (F.unit _ ht') (hR s ht)

end GsqgSingular.BareGlue
