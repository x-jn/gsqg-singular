/- Jianuo Xu, 2026. CC BY 4.0.
   Extends the column calculation of GsqgSingular.FlowJacobian, adapted
   from x-jn/gsqg-blowup, Gsqg/FlowJacobian.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FlowCriterion
public import GsqgSingular.MovingFrame

@[expose] public section

/-!
# The actual first column of the smooth flow

The moving frame is compared to the full solution along an actual
characteristic. Exact agreement of its matrix with the velocity derivative
is required. In particular, the statement does not identify a frame of an
individual strip with the deformation of the full solution.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular
namespace FlowJacobian
open TorusFlow

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity} {X Y : ℝ → Point}

def Variation (S : ℝ) (u : Velocity) (X Y : ℝ → Point) : Prop :=
  ∀ t ∈ Icc 0 S, HasDerivWithinAt Y (fderiv ℝ (u t) (X t) (Y t)) (Icc 0 S) t

theorem variation_derivative (h : Solves α f S θ u) (hX : Trajectory S u X)
    (hY : Variation S u X Y) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => fderiv ℝ (back (of_solves h) s) (X s) (Y s)) 0 t := by
  have hm := back_interior h ht (X t)
  have hd := ((hm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hp := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
    ((hX t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hy := (hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hf := hp.clm_apply ((hasDerivAt_const t (0:ℝ)).prodMk hy)
  apply hf.congr_deriv _ |>.congr_of_eventuallyEq
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (space_eval h hs (X s) (Y s)).symm
  · change fderiv ℝ (fderiv ℝ (back (of_solves h)).uncurry) (t,X t) (1,u t (X t)) (0,Y t) +
      fderiv ℝ (back (of_solves h)).uncurry (t,X t) (0,fderiv ℝ (u t) (X t) (Y t)) = 0
    rw [space_eval h ht, mixed_rate h ht, neg_add_cancel]

private theorem constant_column {A : ℝ → Point} (hc : ContinuousOn A (Icc 0 S))
    (hd : ∀ r ∈ Ioo 0 S, HasDerivAt A 0 r) (ht : t ∈ Icc 0 S) : A t = A 0 := by
  rcases ht.1.eq_or_lt with h0|hp
  · rw [← h0]
  have h (L : Point →L[ℝ] ℝ) : L (A t) = L (A 0) := by
    have hL (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt (L ∘ A) 0 r :=
      (L.hasFDerivAt.comp_hasDerivAt r (hd r ⟨hr.1,hr.2.trans_le ht.2⟩)).congr_deriv
        (map_zero L)
    obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope (L ∘ A) (fun _ => 0) hp
      (L.continuous.comp_continuousOn (hc.mono (Icc_subset_Icc_right ht.2))) hL
    rw [sub_zero, eq_div_iff hp.ne', zero_mul] at he
    exact sub_eq_zero.mp he.symm
  exact Prod.ext (h (.fst ℝ ℝ ℝ)) (h (.snd ℝ ℝ ℝ))

theorem inverse_variation (h : Solves α f S θ u) (hX : Trajectory S u X)
    (hY : Variation S u X Y) (ht : t ∈ Icc 0 S) :
    fderiv ℝ (back (of_solves h) t) (X t) (Y t) = Y 0 := by
  have hc := (ContDiffOn.fderiv_right (n := ∞) (f := back (of_solves h)) isOpen_univ
    (back_smooth (of_solves h) h.velocitySmooth)).continuousOn
  have hx : ContinuousOn (fun s => (s,X s)) (Icc 0 S) :=
    continuousOn_id.prodMk (HasDerivWithinAt.continuousOn hX)
  have ha := (hc.comp hx (fun _ ht => ⟨ht,trivial⟩)).clm_apply
    (HasDerivWithinAt.continuousOn hY)
  have he := constant_column ha (fun _ hr => variation_derivative h hX hY hr) ht
  change fderiv ℝ (back (of_solves h) t) (X t) (Y t) =
    fderiv ℝ (back (of_solves h) 0) (X 0) (Y 0) at he
  rw [he, back_zero, fderiv_id]
  rfl

theorem forward_variation (h : Solves α f S θ u) (hX : Trajectory S u X)
    (hY : Variation S u X Y) (b : Icc 0 S) :
    fderiv ℝ (flow (of_solves h) (start (of_solves h)) b) (X 0) (Y 0) = Y b := by
  let k := of_solves h
  let P := flow k (start k) b
  have hid : (P : Point → Point) ∘ back k b = id := by
    funext x
    rw [Function.comp_apply, back_eq _ b.property]
    exact P.apply_symm_apply x
  have hp := ((flow_jacobian h (start k) b).smooth.differentiable (by simp))
  have hb : Differentiable ℝ (back k b) := by
    rw [back_eq _ b.property]
    exact (flow_jacobian h b (start k)).smooth.differentiable (by simp)
  have he := fderiv_comp (X b) (hp (back k b (X b))) (hb (X b))
  change fderiv ℝ ((P : Point → Point) ∘ back k b) (X b) =
    (fderiv ℝ P (back k b (X b))).comp (fderiv ℝ (back k b) (X b)) at he
  rw [hid, fderiv_id, back_trace k hX b.property] at he
  have hh := congrArg (fun L : Point →L[ℝ] Point => L (Y b)) he
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hh
  rw [inverse_variation h hX hY b.property] at hh
  exact hh.symm

theorem flow_variation (h : Solves α f S θ u) (hX : Trajectory S u X)
    (hY : Variation S u X Y) (a b : Icc 0 S) :
    fderiv ℝ (flow (of_solves h) a b) (X a) (Y a) = Y b := by
  let k := of_solves h
  have he : ⇑(flow k a b) = flow k (start k) b ∘ flow k a (start k) :=
    funext fun x => (flow_trans k a (start k) b x).symm
  rw [he, fderiv_comp _ ((flow_jacobian h (start k) b).smooth.differentiable (by simp) _)
    ((flow_jacobian h a (start k)).smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, ← back_eq k a.property, back_trace k hX a.property,
    inverse_variation h hX hY a.property]
  exact forward_variation h hX hY b

end FlowJacobian

namespace MovingFrame.Frame
open TorusFlow

variable {α S : ℝ} {f : Field} {θ : Path} {u : Velocity} {X : ℝ → Point}
  {M : ℝ → Mat} (F : Frame S M)

theorem physical_variation (hM : ∀ r ∈ Icc 0 S, M r = fderiv ℝ (u r) (X r)) :
    FlowJacobian.Variation S u X (fun r => F.g r • F.e r) := by
  intro r hr
  rw [← hM r hr]
  exact F.first_column hr

theorem physical_column (h : Solves α f S θ u) (hX : Trajectory S u X)
    (hM : ∀ r ∈ Icc 0 S, M r = fderiv ℝ (u r) (X r)) (b : Icc 0 S) :
    fderiv ℝ (flow (of_solves h) (start (of_solves h)) b) (X 0) (1,0) =
      F.g b • F.e b := by
  have hv := FlowJacobian.forward_variation h hX (F.physical_variation hM) b
  rwa [F.g_zero, F.e_zero, one_smul] at hv

end MovingFrame.Frame

namespace Clock
open SmoothStability TorusFlow MovingFrame

/-- Euclidean size of the horizontal first column at the origin. -/
def horizontalStretch (D : Smooth × Smooth) : ℝ :=
  let v := fderiv ℝ (translate D) 0 (1,0)
  Real.sqrt (dot v v)

theorem continuous_horizontalStretch : Continuous horizontalStretch := by
  have hv : Family translate := ((Family.constant (P := Smooth × Smooth) contDiff_id).prod
    (family_vector continuous_id)).post (g := fun z : Point × Point => z.1 + z.2)
      (contDiff_fst.add contDiff_snd)
  have hc : Continuous (fun D => fderiv ℝ (translate D) 0 (1,0)) :=
    (hv.deriv.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  exact ((hc.fst.mul hc.fst).add (hc.snd.mul hc.snd)).sqrt

variable {α R T : ℝ} {f : Smooth} {θ : Path} {u : Velocity} {M : ℝ → Mat}

theorem frame_stretch (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T) (B : ℝ)
    (h : Solves α f.val R θ u) (hf : ∀ x, f.val (-x) = f.val x)
    (hB : ∀ r ∈ Icc 0 R, h4 (θ r) ≤ B) (hR : R ≤ T)
    (F : Frame R M) (hM : ∀ r ∈ Icc 0 R, M r = fderiv ℝ (u r) 0) (a : Icc 0 R) :
    horizontalStretch (displacementHistory hα hu B hT f
      (⟨0,left_mem_Icc.mpr hT.le⟩,⟨a,a.property.1,a.property.2.trans hR⟩)) = F.g a := by
  let D := displacementHistory hα hu B hT f
    (⟨0,left_mem_Icc.mpr hT.le⟩,⟨a,a.property.1,a.property.2.trans hR⟩)
  have he : translate D = flow (of_solves h) (start (of_solves h)) a := by
    funext x
    exact (displacementHistory_eq hα hu B hT f _ _ x).trans
      (congrArg (fun e : Point ≃ Point => e x)
        (clockFlow_agrees hα hu B hT h hB hR (start (of_solves h)) a))
  let X := tracePath (of_solves h) (start (of_solves h)) 0
  have hx (r : ℝ) (hr : r ∈ Icc 0 R) : X r = 0 :=
    FlowReflection.origin_fixed hα hu h hf _ ⟨r,hr⟩
  have hm (r : ℝ) (hr : r ∈ Icc 0 R) : M r = fderiv ℝ (u r) (X r) := by
    rw [hx r hr, hM r hr]
  have hc := F.physical_column (X := X) h
    (trace_solves (of_solves h) (start (of_solves h)) 0) hm a
  rw [hx 0 (left_mem_Icc.mpr h.positive.le)] at hc
  unfold horizontalStretch
  rw [he, hc]
  exact F.column_length a.property

/-- A sufficient condition on actual first-column stretching. Estimates for
individual strip frames still have to be combined to control the full matrix. -/
theorem compact_frame_failure (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    {K : Set Smooth} (hk : IsCompact K) (he : ∀ f ∈ K, ∀ x, f.val (-x) = f.val x)
    (h : ∀ A : ℝ, ∃ f ∈ K, ∃ R ≤ T, ∃ θ u, Solves α f.val R θ u ∧
      ∃ (M : ℝ → Mat) (F : Frame R M), (∀ r ∈ Icc 0 R, M r = fderiv ℝ (u r) 0) ∧
        ∃ a : Icc 0 R, A < F.g a) :
    ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine compact_flow_failure hα hu hT hk continuous_horizontalStretch fun A => ?_
  obtain ⟨f,hf,R,hR,θ,u,hsol,M,F,hm,a,hg⟩ := h A
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (hsol.hs_continuous 4).sqrt
  have hb (r : ℝ) (hr : r ∈ Icc 0 R) : h4 (θ r) ≤ B := hB (mem_image_of_mem _ hr)
  exact ⟨f,hf,B,⟨0,left_mem_Icc.mpr hT.le⟩,⟨a,a.property.1,a.property.2.trans hR⟩,
    hg.trans_eq (frame_stretch hα hu hT B hsol (he f hf) hb hR F hm a).symm⟩

end Clock
end GsqgSingular
