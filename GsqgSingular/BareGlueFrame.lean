/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergy
public import GsqgSingular.BareTangentCell
public import GsqgSingular.EarlyEnergyMixed

@[expose] public section

/-!
# The central correction in physical coordinates

The central and bare scalar agree off a compact set only after
subtracting the slow local solution. It is this difference that is
placed on the period cell. The bounds below keep the dependence on
the physical scale in each derivative, including derivatives of the
chart across cell boundaries.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open GlobalEnergy MovingFrame
open RecoveryEnergy (frame_radius transpose_radius)
open BareTangent (fold fold_periodic fold_local fold_cell)

variable {R D δ A C : ℝ} {e x z : Point} {n : ℕ} {w : Word}
variable {f v B W Wb : Field}

theorem mat_smul (c : ℝ) (A : Mat) (x : Point) : (c • A) x = c • A x := rfl

def toPhysical (δ : ℝ) (e : Point) : Mat := δ • rotation e

def toPlane (δ : ℝ) (e : Point) : Mat := δ⁻¹ • transpose e

def place (δ : ℝ) (e : Point) (v : Field) : Field :=
  fold (v ∘ toPlane δ e)

def paste (δ : ℝ) (e : Point) (B v : Field) : Field :=
  B + place δ e v

theorem toPlane_physical (hδ : 0 < δ) (he : dot e e = 1) (z : Point) :
    toPlane δ e (toPhysical δ e z) = z := by
  change δ⁻¹ • transpose e (δ • rotation e z) = z
  rw [map_smul, transpose_rotation he, inv_smul_smul₀ hδ.ne']

theorem toPhysical_plane (hδ : 0 < δ) (he : dot e e = 1) (x : Point) :
    toPhysical δ e (toPlane δ e x) = x := by
  change δ • rotation e (δ⁻¹ • transpose e x) = x
  rw [map_smul, rotation_transpose he, smul_inv_smul₀ hδ.ne']

theorem physical_norm (hδ : 0 < δ) (he : dot e e = 1) (z : Point) :
    ‖toPhysical δ e z‖ ≤ 2 * δ * ‖z‖ := by
  change ‖δ • rotation e z‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hr := (PV.norm_le_radius (rotation e z)).trans
    ((frame_radius he z).le.trans (PV.Convolution.radius_le_twice z))
  exact (mul_le_mul_of_nonneg_left hr hδ.le).trans_eq (by ring)

theorem norm_box (hz : z ∈ box D) : ‖z‖ ≤ D := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨hz.1.1,hz.2.1⟩) (abs_le.mpr ⟨hz.1.2,hz.2.2⟩)

theorem box_norm (hz : ‖z‖ ≤ D) : z ∈ box D := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
    abs_le, abs_le] at hz
  exact ⟨⟨hz.1.1,hz.2.1⟩,⟨hz.1.2,hz.2.2⟩⟩

theorem physical_cell (hδ : 0 < δ) (he : dot e e = 1)
    (hD : 2 * δ * D ≤ π) (hz : z ∈ box D) :
    toPhysical δ e z ∈ cell :=
  box_norm ((physical_norm hδ he z).trans
    ((mul_le_mul_of_nonneg_left (norm_box hz) (by positivity)).trans hD))

/-- Hypotheses on the plane correction, prior to periodization. -/
def Confined (R : ℝ) (v : Field) : Prop := ∀ z, v z ≠ 0 → ‖z‖ ≤ R

theorem Confined.before (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1) :
    Confined (2 * δ * R) (v ∘ toPlane δ e) := by
  intro x hx
  have hr := physical_norm hδ he (toPlane δ e x)
  rw [toPhysical_plane hδ he] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (hv _ hx) (by positivity))

theorem Confined.vanish (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) :
    ∀ x, 1 ≤ ‖x‖ → (v ∘ toPlane δ e) x = 0 := by
  intro x hx
  by_contra hne
  exact not_le.mpr hR (hx.trans (hv.before hδ he x hne))

theorem Confined.center (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hx : x ∈ cell) :
    place δ e v =ᶠ[𝓝 x] v ∘ toPlane δ e := by
  have hn : ‖x‖ < π+1 := (BareTangent.cell_norm hx).trans_lt (by linarith)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
  exact fold_cell (hv.vanish hδ he hR) hy

theorem Confined.placed (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hx : x ∈ cell) (hn : place δ e v x ≠ 0) :
    ‖x‖ ≤ 2 * δ * R :=
  hv.before hδ he x (by rwa [← (hv.center hδ he hR hx).eq_of_nhds])

theorem Confined.frame (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hz : toPhysical δ e z ∈ cell) :
    GlobalEnergy.frame δ (rotation e) (place δ e v) =ᶠ[𝓝 z] v := by
  have ht := (hv.center hδ he hR hz).comp_tendsto (toPhysical δ e).continuous.continuousAt
  filter_upwards [ht] with y hy
  change place δ e v (toPhysical δ e y) = v (toPlane δ e (toPhysical δ e y)) at hy
  rw [toPlane_physical hδ he] at hy
  exact hy

/-- The discrepancy at the center is exactly the discrepancy of the two
bare solutions. No derivative of the central wave enters this identity. -/
theorem paste_error (hv : Confined R (W-Wb)) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hz : toPhysical δ e z ∈ cell) (B : Field) :
    frame δ (rotation e) (paste δ e B (W-Wb)) - W =ᶠ[𝓝 z]
      frame δ (rotation e) B - Wb := by
  filter_upwards [hv.frame hδ he hR hz] with y hy
  change B (toPhysical δ e y) + frame δ (rotation e) (place δ e (W-Wb)) y - W y =
    B (toPhysical δ e y) - Wb y
  rw [hy, Pi.sub_apply]
  ring

theorem paste_error_jet (hv : Confined R (W-Wb)) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hD : 2 * δ * D ≤ π) (hz : z ∈ box D)
    (B : Field) (w : Word) :
    jet 1 w (frame δ (rotation e) (paste δ e B (W-Wb)) - W) z =
      jet 1 w (frame δ (rotation e) B - Wb) z :=
  jet_local (paste_error hv hδ he hR (physical_cell hδ he hD hz) B) 1 w

theorem Confined.regular (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hc : ContDiff ℝ n v) :
    FinReg n (place δ e v) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_,fold_periodic _⟩
  obtain ⟨k,hk⟩ := fold_local (hv.vanish hδ he hR) y
  exact ((hc.comp (toPlane δ e).contDiff).comp
    (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hk

theorem vectors_radius (w : Word) (i : Fin w.length) :
    PV.radius (EarlyEnergy.vectors w i) = 1 := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons j w ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [EarlyEnergy.vectors, Fin.cons_zero, one_smul]
      cases j <;> simp [PV.radius, PV.sqLen, axis]
    · simp only [EarlyEnergy.vectors, Fin.cons_succ]
      exact ih k

/-- Tests of the iterated derivative corresponding to a scaled word. -/
theorem jet_vectors (hf : ContDiff ℝ n f) (δ : ℝ) (hw : w.length ≤ n) :
    jet δ w f = fun x =>
      iteratedFDeriv ℝ w.length f x (fun i => δ • EarlyEnergy.vectors w i) := by
  induction w with
  | nil =>
    funext x
    simp only [jet, List.length_nil, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega)]
    funext x
    have hd := hf.differentiable_iteratedFDeriv (m := w.length)
      (by exact_mod_cast (show w.length < n from hw)) x
    change _ = iteratedFDeriv ℝ (w.length+1) f x
      (fun j => δ • Fin.cons (α := fun _ : Fin (w.length+1) => Point)
        ((1:ℝ) • axis i) (EarlyEnergy.vectors w) j)
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, one_smul, Fin.tail_def, Fin.cons_succ]
    rfl

/-- Exact formula in a translated chart. Each physical derivative is
multiplied by the width before the inverse frame is applied. -/
theorem Confined.jet (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hc : ContDiff ℝ n v) (hw : w.length ≤ n) (x : Point) :
    ∃ k : Mode, GlobalEnergy.jet δ w (place δ e v) x =
      iteratedFDeriv ℝ w.length v (toPlane δ e (x-lattice k))
        (fun i => transpose e (EarlyEnergy.vectors w i)) := by
  obtain ⟨k,hk⟩ := fold_local (hv.vanish hδ he hR) x
  refine ⟨k,?_⟩
  rw [congrFun (jet_vectors (hv.regular hδ he hR hc).1 δ hw) x, place,
    (hk.iteratedFDeriv ℝ w.length).eq_of_nhds, iteratedFDeriv_comp_sub,
    (toPlane δ e).iteratedFDeriv_comp_right hc _ (by exact_mod_cast hw)]
  have hsmul (y : Point) : toPlane δ e (δ • y) = transpose e y := by
    rw [toPlane,mat_smul,map_smul,inv_smul_smul₀ hδ.ne']
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hsmul]

/-- These are ordinary unweighted bounds on the plane. -/
def PlaneBound (n : ℕ) (v : Field) (A : ℝ) : Prop :=
  ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j v z‖ ≤ A

theorem Confined.bound (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hc : ContDiff ℝ n v) (ha : PlaneBound n v A) :
    SupBound δ n (place δ e v) A := by
  intro w hw x
  obtain ⟨k,hk⟩ := hv.jet hδ he hR hc hw x
  rw [hk, ← Real.norm_eq_abs]
  let g := iteratedFDeriv ℝ w.length v (toPlane δ e (x-lattice k))
  refine (g.le_opNorm _).trans ?_
  have hs : (∏ i, ‖transpose e (EarlyEnergy.vectors w i)‖) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact (PV.norm_le_radius _).trans_eq ((transpose_radius he _).trans (vectors_radius w i))
  exact (mul_le_of_le_one_right (norm_nonneg g) hs).trans (ha _ hw _)

theorem paste_bound (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2 * δ * R < 1) (hc : ContDiff ℝ n v) (ha : PlaneBound n v A)
    (hB : FinReg n B) (hb : SupBound δ n B C) :
    SupBound δ n (paste δ e B v) (C+A) := by
  intro w hw x
  rw [paste, hB.add_jet (hv.regular hδ he hR hc) δ hw, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hb w hw x) (hv.bound hδ he hR hc ha w hw x))

theorem paste_periodic (δ : ℝ) (e : Point) (hB : Periodic B) (v : Field) :
    Periodic (paste δ e B v) :=
  fun x k => congrArg₂ (· + ·) (hB x k) (fold_periodic (v ∘ toPlane δ e) x k)

theorem paste_initial (hδ : 0 < δ) (he : dot e e = 1)
    {v₀ : Field} (hv : Confined R (v-v₀)) (hR : 2 * δ * R < 1)
    (hc : ContDiff ℝ n (v-v₀)) (ha : PlaneBound n (v-v₀) A) (B : Field) :
    SupBound δ n (paste δ e B v - paste δ e B v₀) A := by
  have h : paste δ e B v - paste δ e B v₀ = place δ e (v-v₀) := by
    funext x
    change (B x + place δ e v x) - (B x + place δ e v₀ x) =
      place δ e v x - place δ e v₀ x
    abel
  rw [h]
  exact hv.bound hδ he hR hc ha

theorem paste_support (hv : Confined R v) (hδ : 0 < δ) (he : dot e e = 1) (B : Field) :
    tsupport (paste δ e B v) ⊆ tsupport B ∪
      BareTangent.copies (Metric.closedBall 0 (2 * δ * R)) := by
  have h : tsupport (place δ e v) ⊆ BareTangent.copies (Metric.closedBall 0 (2 * δ * R)) :=
    BareTangent.fold_support (isCompact_closedBall _ _)
      (fun y hy => mem_closedBall_zero_iff.mpr (hv.before hδ he y hy))
  exact (tsupport_add _ _).trans (union_subset_union_right _ h)

end GsqgSingular.BareGlue
