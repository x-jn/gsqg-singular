/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMixedJet
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public section

/-!
# Joint smoothness of the zero-average periodic kernel away from lattice points

The margin crosses the seams of the period cell. Coordinate derivatives
are first shown to be jointly continuous there. They then assemble into
the actual Fréchet derivative, at every order.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.Riesz

variable {α : ℝ} {z : Point}

abbrev patch := margin ×ˢ margin

theorem patch_open : IsOpen patch := margin_open.prod margin_open

theorem correctionJet_continuous (ha : 1 < α) (hb : α < 2)
    (w : List Axis) (hz : z ∈ patch) :
    ContinuousAt (Function.uncurry (correctionJet α w)) z := by
  let H := (3^(w++[Axis.h]).length * (w++[Axis.h]).length.factorial:ℝ) *
    ∑' j, imageWeight α j
  have hp (X : Point) (hX : X ∈ patch) :
      ‖correctionJet α w X.1 X.2 - correctionJet α w z.1 X.2‖ ≤ H * ‖X.1-z.1‖ :=
    (convex_Ioo _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun x => correctionJet α w x X.2)
      (fun x hx => (correctionJet_deriv ha hb hx hX.2 w).1.hasDerivWithinAt)
      (fun _ hx => correctionJet_margin ha hb hx hX.2 (by simp)) hz.1 hX.1
  have ht : Tendsto (fun X : Point => H * ‖X.1-z.1‖) (𝓝 z) (𝓝 0) := by
    simpa using (show ContinuousAt (fun X : Point => H * ‖X.1-z.1‖) z by fun_prop).tendsto
  have hu : Tendsto (fun X : Point => correctionJet α w X.1 X.2 - correctionJet α w z.1 X.2)
      (𝓝 z) (𝓝 0) :=
    squeeze_zero_norm' (eventually_of_mem (patch_open.mem_nhds hz) hp) ht
  have hv : ContinuousAt (fun X : Point => correctionJet α w z.1 X.2) z :=
    (correctionJet_deriv ha hb hz.1 hz.2 w).2.continuousAt.comp continuousAt_snd
  change Tendsto (fun x : Point => correctionJet α w x.1 x.2) (𝓝 z) (𝓝 (correctionJet α w z.1 z.2))
  simpa using hu.add hv.tendsto

private def along (t : ℝ) := t • (ContinuousLinearMap.id ℝ ℝ)

theorem correctionJet_fderiv (ha : 1 < α) (hb : α < 2)
    (w : List Axis) (hz : z ∈ patch) :
    HasFDerivAt (Function.uncurry (correctionJet α w))
      (correctionJet α (w++[Axis.h]) z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        correctionJet α (w++[Axis.v]) z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  let d (a : Axis) (x y : ℝ) := along (correctionJet α (w++[a]) x y)
  have hc (a : Axis) : ContinuousAt (Function.uncurry (d a)) z :=
    (correctionJet_continuous ha hb (w++[a]) hz).smul continuousAt_const
  have he : correctionJet α (w++[Axis.h]) z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        correctionJet α (w++[Axis.v]) z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (d .h z.1 z.2).coprod (d .v z.1 z.2) := by
    apply ContinuousLinearMap.ext
    intro X
    simp [d,along]
  rw [he]
  refine (hasStrictFDerivAt_uncurry_coprod (u:=z) (f:=correctionJet α w)
    (f₁:=d .h) (f₂:=d .v) ?_ ?_ (hc .h) (hc .v)).hasFDerivAt
  · filter_upwards [patch_open.mem_nhds hz] with u hu
    have hh := (correctionJet_deriv ha hb hu.1 hu.2 w).1.hasFDerivAt
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro x
    change correctionJet α (w++[Axis.h]) u.1 u.2 * x = x * correctionJet α (w++[Axis.h]) u.1 u.2
    exact mul_comm _ _
  · filter_upwards [patch_open.mem_nhds hz] with u hu
    have hh := (correctionJet_deriv ha hb hu.1 hu.2 w).2.hasFDerivAt
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro x
    change correctionJet α (w++[Axis.v]) u.1 u.2 * x = x * correctionJet α (w++[Axis.v]) u.1 u.2
    exact mul_comm _ _

theorem correctionJet_smooth (ha : 1 < α) (hb : α < 2) (w : List Axis) :
    ContDiffOn ℝ ∞ (Function.uncurry (correctionJet α w)) patch := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hz => (correctionJet_continuous ha hb w hz).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen patch_open]
    refine ⟨fun _ hz => (correctionJet_fderiv ha hb w hz).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (((ih (w++[Axis.h])).smul (contDiffOn_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      ((ih (w++[Axis.v])).smul (contDiffOn_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr
      (fun _ hz => (correctionJet_fderiv ha hb w hz).fderiv)

theorem periodicGreen_smooth (ha : 1 < α) (hb : α < 2) (hz : z ∈ patch) (hn : z ≠ 0) :
    ContDiffAt ℝ ∞ (periodicGreen α) z := by
  have hs : ContDiffAt ℝ ∞ (fun x : Point => G α x.1 x.2) z := by
    have hp : z.1^2 + z.2^2 ≠ 0 := by
      rw [← GraphKernel.radius_sq z.1 z.2]
      exact pow_ne_zero _ (GraphKernel.radius_pos (r:=z.1) (v:=z.2) hn).ne'
    unfold G GraphKernel.potential
    exact contDiffAt_const.mul (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).rpow_const_of_ne hp)
  refine (((correctionJet_smooth ha hb []).contDiffAt (patch_open.mem_nhds hz)).add hs).congr_of_eventuallyEq ?_
  filter_upwards [patch_open.mem_nhds hz] with y hy
  simp only [Function.uncurry,correctionJet_nil ha hb hy.1 hy.2,
    correction,Prod.mk.eta,sub_add_cancel]

end GsqgSingular.Riesz
