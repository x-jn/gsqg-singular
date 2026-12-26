/- Jianuo Xu, 2026. CC BY 4.0.
   The spatial increment argument specializes this project's FlowMaterial.lean. -/
module

public import GsqgSingular.EarlyProfileFlow

@[expose] public section

/-!
# Terminal transport on the plane

The change of the spatial argument along a characteristic has a derivative
even before a time derivative of the scalar has been established. This
proves the transport equation on the whole closed interval, including the
two endpoints.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Asymptotics NNReal

namespace GsqgSingular.EarlyProfile
open TorusFlow (Trajectory Slab)

variable {S t : ℝ} {u v : Velocity} {q : Path} {g : Field} {X : ℝ → Point}
  {n : ℕ} {K : ℝ≥0}

/-- Contribution of a moving spatial argument to the material derivative. -/
theorem spatial_increment (hq : Spatial S (n+1) q)
    (hX : Trajectory S u X) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => q r (X r) - q r (X t))
      (fderiv ℝ (q t) (X t) (u t (X t))) (Icc 0 S) t := by
  let L := fderiv ℝ (q t) (X t)
  have hc : ContinuousOn (fun z : ℝ × Point => fderiv ℝ (q z.1) z.2) (Slab S) :=
    hq.deriv.continuousOn
  have hrem : (fun r => q r (X r) - q r (X t) - L (X r - X t))
      =o[𝓝[Icc 0 S] t] fun r => X r - X t := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
      (hc (t,X t) ⟨ht,trivial⟩) ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ),
      (hX t ht).continuousWithinAt.preimage_mem_nhdsWithin (ball_mem_nhds (X t) hδ)]
      with r hr hrt hXr
    have hs (z) (_ : z ∈ ball (X t) δ) :
        HasFDerivWithinAt (q r) (fderiv ℝ (q r) z) (ball (X t) δ) z :=
      ((hq.1 r hr).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
    have hb (z : Point) (hz : z ∈ ball (X t) δ) : ‖fderiv ℝ (q r) z - L‖ ≤ ε := by
      rw [← dist_eq_norm]
      refine (hd (x := (r,z)) ⟨hr,trivial⟩ ?_).le
      rw [Prod.dist_eq]
      exact max_lt hrt hz
    exact (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' hs hb
      (mem_ball_self hδ) hXr
  have hR := hrem.trans_isBigO (hX t ht).differentiableWithinAt.isBigO_sub
  have hD : HasDerivWithinAt (L ∘ X) (L (u t (X t))) (Icc 0 S) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)
  refine HasDerivWithinAt.of_isLittleO ((hR.add hD.isLittleO).congr' ?_ EventuallyEq.rfl)
  filter_upwards with r
  simp only [Function.comp_apply, map_sub, L]
  abel

theorem transport_of_constant (hq : Spatial S (n+1) q) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) (hc : ∀ r ∈ Icc 0 S, q r (X r) = q t (X t)) :
    HasDerivWithinAt (fun r => q r (X t))
      (-(fderiv ℝ (q t) (X t) (u t (X t)))) (Icc 0 S) t := by
  have hz : HasDerivWithinAt (fun r => q r (X r)) 0 (Icc 0 S) t :=
    (hasDerivWithinAt_const t (Icc 0 S) (q t (X t))).congr_of_mem hc ht
  simpa only [zero_sub, sub_sub_cancel] using! hz.fun_sub (spatial_increment hq hX ht)

/-- Pull a terminal value back from time S. -/
def Drift.pull (h : Drift S K v) (hS : 0 ≤ S) (g : Field) : Path :=
  fun t x => g (h.path (projIcc 0 S hS t) x S)

theorem Drift.pull_apply (h : Drift S K v) (hS : 0 ≤ S) (g : Field)
    (ht : t ∈ Icc 0 S) (x : Point) :
    h.pull hS g t x = g (h.path ⟨t,ht⟩ x S) := by
  rw [Drift.pull,projIcc_of_mem hS ht]

theorem Drift.pull_terminal (h : Drift S K v) (hS : 0 ≤ S) (g : Field) :
    h.pull hS g S = g := by
  funext x
  let b : Icc 0 S := ⟨S,right_mem_Icc.mpr hS⟩
  exact (h.pull_apply hS g b.property x).trans (congrArg g (h.path_start b x))

theorem Drift.pull_material (h : Drift S K v) (hS : 0 ≤ S) (g : Field)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) :
    h.pull hS g t (X t) = g (X S) := by
  let a : Icc 0 S := ⟨t,ht⟩
  rw [h.pull_apply hS g ht]
  exact congrArg g (h.unique (h.path_solves a _) hX a
    (h.path_start a _) (right_mem_Icc.mpr hS))

theorem Drift.pull_range (h : Drift S K v) (hS : 0 ≤ S)
    (hg : ∀ x, g x ∈ Icc 0 1) (t : ℝ) (x : Point) :
    h.pull hS g t x ∈ Icc 0 1 :=
  hg _

theorem Drift.pull_even (h : Drift S K v) (hS : 0 ≤ S)
    (ho : ∀ r ∈ Icc 0 S, ∀ x, v r (-x) = -v r x) (hg : ∀ x, g (-x) = g x)
    (t : ℝ) (x : Point) : h.pull hS g t (-x) = h.pull hS g t x := by
  let b : Icc 0 S := ⟨S,right_mem_Icc.mpr hS⟩
  exact (congrArg g (h.path_odd ho (projIcc 0 S hS t) b x)).trans (hg _)

theorem Drift.pull_continuous (h : Drift S K v) (hS : 0 ≤ S) (hg : Continuous g) :
    Continuous (h.pull hS g).uncurry := by
  let b : Icc 0 S := ⟨S,right_mem_Icc.mpr hS⟩
  exact hg.comp (h.path_continuous.comp
    ((((continuous_projIcc (h := hS)).comp continuous_fst).prodMk (continuous_const (y := b))).prodMk
      continuous_snd))

theorem Drift.pull_spatial (h : Drift S K v) (hS : 0 ≤ S) (hv : Spatial S n v)
    (hg : ContDiff ℝ n g) : Spatial S n (h.pull hS g) := by
  let b : Icc 0 S := ⟨S,right_mem_Icc.mpr hS⟩
  have hu : Families n S (fun _ : Icc 0 S => v) :=
    (spatial_iff.mp hv).reindex continuous_snd
  have hx := Drift.jets_path (fun _ => h) hu continuous_id (continuous_const (y := b))
  have he : (fun t : Icc 0 S => h.pull hS g t) =
      (fun t : Icc 0 S => g ∘ fun x => h.path t x S) :=
    funext fun t => funext fun x => h.pull_apply hS g t.property x
  rw [spatial_iff, he]
  exact (CJets.constant hg).comp hx

theorem Drift.pull_transport (h : Drift S K v) (hS : 0 ≤ S) (hv : Spatial S (n+1) v)
    (hg : ContDiff ℝ (n+1 : ℕ) g) : Transport S v (h.pull hS g) := by
  intro t ht x
  obtain ⟨X,hX,he⟩ := h.through ⟨t,ht⟩ x
  subst x
  exact transport_of_constant (h.pull_spatial hS hv hg) hX ht
    (fun r hr => (h.pull_material hS g hX hr).trans (h.pull_material hS g hX ht).symm)

end GsqgSingular.EarlyProfile
