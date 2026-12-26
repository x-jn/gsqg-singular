/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FlowImplicit.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Smooth dependence for the contraction defining a flow

For the ODE in ou:local one of the parameters can be an endpoint of
a closed interval. The contraction acts on a Banach space of curves.
All differentiations in the parameter take place within its given set.
-/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal Topology

namespace GsqgSingular.FlowImplicit

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set X} {H : X × Y → Y} {g : X → Y} {K : ℝ≥0}
  {x : X} {L : X × Y →L[ℝ] Y}

/-- Solve the linearized equation Dv = L(v,Dv). -/
def linearization (L : X × Y →L[ℝ] Y) : X →L[ℝ] Y :=
  (Ring.inverse (1 - L.comp (inr ℝ X Y))).comp (L.comp (inl ℝ X Y))

theorem linearization_eq (hu : IsUnit (1 - L.comp (inr ℝ X Y))) :
    L.comp ((ContinuousLinearMap.id ℝ X).prod (linearization L)) = linearization L := by
  ext v
  have h := congrArg (fun A : Y →L[ℝ] Y => A (L (v,0))) (Ring.mul_inverse_cancel _ hu)
  change linearization L v - L (0, linearization L v) = L (v,0) at h
  change L (v, linearization L v) = linearization L v
  refine Eq.trans ?_ (sub_eq_iff_eq_add.mp h).symm
  rw [← map_add]
  simp

/-- In the second variable the whole Banach space is available, hence the
restriction of any joint differential is bounded by the contraction factor. -/
theorem vertical_bound (hx : x ∈ s) {y : Y}
    (hH : HasFDerivWithinAt H L (s ×ˢ univ) (x, y))
    (hL : LipschitzWith K (fun z => H (x,z))) :
    ‖L.comp (inr ℝ X Y)‖ ≤ K := by
  have hv : HasFDerivAt (fun z => H (x,z)) (L.comp (inr ℝ X Y)) y :=
    hH.comp_hasFDerivAt y (hasFDerivAt_prodMk_right _ _)
      (Eventually.of_forall fun _ => ⟨hx, trivial⟩)
  rw [← hv.fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ hL

/-- The affine prediction has a first-order residual equal to zero.
The contraction estimate controls its error against the actual fixed point
even before continuity of that point as a function of the parameters is known. -/
theorem derivative_of_linearization (hx : x ∈ s)
    (hH : HasFDerivWithinAt H L (s ×ˢ univ) (x, g x))
    (hk : K < 1) (hL : ∀ z ∈ s, LipschitzWith K (fun y => H (z,y)))
    (hg : ∀ z ∈ s, H (z,g z) = g z)
    {D : X →L[ℝ] Y} (hD : L.comp ((ContinuousLinearMap.id ℝ X).prod D) = D) :
    HasFDerivWithinAt g D s x := by
  let q (z : X) := g x + (D z - D x)
  have hqx : q x = g x := by simp [q]
  have hq : HasFDerivAt q D x := (D.hasFDerivAt.sub_const (D x)).const_add (g x)
  have hr : HasFDerivWithinAt (fun z => H (z, q z)) D s x := by
    rw [← hqx] at hH
    have hc := hH.comp (s := s) (t := s ×ˢ (univ : Set Y)) x ((hasFDerivAt_id x).prodMk hq).hasFDerivWithinAt
      (fun _ hz => ⟨hz, trivial⟩)
    rw [hD] at hc
    exact hc
  apply HasFDerivWithinAt.of_isLittleO
  refine (Asymptotics.IsBigO.of_bound (1 - (K : ℝ))⁻¹ ?_).trans_isLittleO hr.isLittleO
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have hc : ContractingWith K (fun y => H (z,y)) := ⟨hk, hL z hz⟩
  have hb := hc.dist_le_of_fixedPoint (q z) (y := g z) (hg z hz)
  rw [dist_comm (q z) (g z), dist_comm (q z), dist_eq_norm, dist_eq_norm,
    div_eq_inv_mul] at hb
  simp only [hqx, hg x hx, map_sub, sub_sub]
  exact hb

variable [CompleteSpace Y]

theorem unit_vertical (hx : x ∈ s) {y : Y}
    (hH : HasFDerivWithinAt H L (s ×ˢ univ) (x, y))
    (hk : K < 1) (hL : LipschitzWith K (fun z => H (x,z))) :
    IsUnit (1 - L.comp (inr ℝ X Y)) :=
  IsUnit.one_sub_of_norm_lt_one
    ((vertical_bound hx hH hL).trans_lt (by exact_mod_cast hk))

/-- Smooth inversion inside the open group of invertible bounded operators. -/
theorem smooth_linearization {n : ℕ} {A : X → X × Y →L[ℝ] Y}
    (ha : ContDiffOn ℝ n A s)
    (hu : ∀ x ∈ s, IsUnit (1 - (A x).comp (inr ℝ X Y))) :
    ContDiffOn ℝ n (fun x => linearization (A x)) s := by
  have hb : ContDiffOn ℝ n (fun x => 1 - (A x).comp (inr ℝ X Y)) s :=
    contDiffOn_const.sub (ha.clm_comp contDiffOn_const)
  have hi : ContDiffOn ℝ n (fun x => Ring.inverse (1 - (A x).comp (inr ℝ X Y))) s := by
    intro x hx
    have hi' : ContDiffAt ℝ n Ring.inverse (1 - (A x).comp (inr ℝ X Y)) := by
      obtain ⟨u, hu'⟩ := hu x hx
      rw [← hu']
      exact contDiffAt_ringInverse ℝ u
    exact hi'.comp_contDiffWithinAt x (hb x hx)
  exact hi.clm_comp (ha.clm_comp contDiffOn_const)

/-- A uniformly contracting family that depends smoothly on parameters has
smooth fixed points on every parameter domain with unique derivatives. -/
theorem smooth (hs : UniqueDiffOn ℝ s)
    (hH : ContDiffOn ℝ ∞ H (s ×ˢ univ))
    (hk : K < 1) (hL : ∀ x ∈ s, LipschitzWith K (fun y => H (x,y)))
    (hg : ∀ x ∈ s, H (x,g x) = g x) : ContDiffOn ℝ ∞ g s := by
  let A (x : X) := fderivWithin ℝ H (s ×ˢ univ) (x, g x)
  have hA (x) (hx : x ∈ s) :
      HasFDerivWithinAt H (A x) (s ×ˢ univ) (x, g x) :=
    (hH.differentiableOn (by simp) (x, g x) ⟨hx, trivial⟩).hasFDerivWithinAt
  have hu (x) (hx : x ∈ s) := unit_vertical hx (hA x hx) hk (hL x hx)
  have hd (x) (hx : x ∈ s) : HasFDerivWithinAt g (linearization (A x)) s x :=
    derivative_of_linearization hx (hA x hx) hk hL hg (linearization_eq (hu x hx))
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr fun x hx => (hd x hx).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    refine ⟨by simp, _, smooth_linearization ?_ hu, hd⟩
    exact (hH.fderivWithin (hs.prod uniqueDiffOn_univ) (by simp)).comp
      (contDiffOn_id.prodMk ih) (fun _ hx => ⟨hx, trivial⟩)

end GsqgSingular.FlowImplicit
