/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffKernel

@[expose] public section

/-! # A smooth solenoidal extension of the far velocity -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GsqgSingular.OffCenter

open Synthesis SmoothLimit
open PV.Convolution (component)

variable {α r : ℝ} {h : Field} {x : Point}

/-- Remove the singularity at kernel scale r, independently of the support.
The identity map keeps the coordinate axes of the physical torus. -/
def smoothExterior (α r : ℝ) (h : Field) :=
  PV.Convolution.exteriorVelocity α r (ContinuousLinearMap.id ℝ Point) h

/-- On a plateau the near contribution is exactly zero, including
plateaux at nonzero scalar values. -/
theorem smoothExterior_eq (ha : 1 < α) (hu : α < 2) (hr : 0 < r)
    (hh : SmoothPeriodic h) (he : ∀ y ∈ closedBall x (2*r), h y = h x) :
    smoothExterior α r h x = velocity α h x := by
  let O := ContinuousLinearMap.id ℝ Point
  have hO : ∀ z, PV.radius (O z) = PV.radius z := fun _ => rfl
  have hz (z : Point) (hz : PV.radius z ≤ 2*r) : h (x-z) - h x = 0 := by
    apply sub_eq_zero.mpr
    refine he _ (mem_closedBall.mpr ?_)
    rw [dist_eq_norm,show x-z-x = -z by abel,norm_neg]
    exact (PV.norm_le_radius z).trans hz
  have hnear (i : Bool) :
      PV.Convolution.action (PV.Convolution.scaled α 1 (PV.Convolution.mask r O) i) h x = 0 := by
    simpa only [PV.Convolution.action,sub_sub_sub_cancel_right] using
      PV.Convolution.square_separated (f := fun y => h y - h x) α 1 hr hO i x hz
  have hv : PV.Convolution.squareVelocity α r O h x = 0 :=
    Prod.ext (hnear false) (hnear true)
  change PV.Convolution.exteriorVelocity α r O h x = _
  rw [PV.Convolution.exteriorVelocity_eq ha hu hr hO hh,Pi.sub_apply,hv,sub_zero]

/-- Equality holds on a neighbourhood. In particular one can differentiate
the equality to any fixed order without differentiating the support. -/
theorem smoothExterior_near (ha : 1 < α) (hu : α < 2) (hr : 0 < r)
    (hh : SmoothPeriodic h) (he : ∀ y ∈ closedBall x (4*r), h y = h x) :
    smoothExterior α r h =ᶠ[𝓝 x] velocity α h := by
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hy' := mem_ball.mp hy
  have h₁ := he y (mem_closedBall.mpr (by linarith))
  refine smoothExterior_eq ha hu hr hh fun z hz => ?_
  refine Eq.trans ?_ h₁.symm
  refine he z (mem_closedBall.mpr ((dist_triangle z y x).trans ?_))
  linarith only [hr,hy',mem_closedBall.mp hz]

/-- One constant works for all radii, all orders and all profiles. No
derivatives enter the norm of the input. -/
theorem smoothExterior_gevrey (ha : 1 < α) (hu : α < 2) :
    ∃ C > 0, ∀ r : ℝ, 0 < r →
    ∀ h : Field, Periodic h → Measurable h → ∀ M : ℝ, (∀ z, |h z| ≤ M) →
      ContDiff ℝ ∞ (smoothExterior α r h) ∧ Periodic (smoothExterior α r h) ∧
      FourierDeriv.divergence (smoothExterior α r h) = 0 ∧
      ∀ (m : ℕ) (x : Point) (i : Bool),
        ‖iteratedFDeriv ℝ m (fun y => component i (smoothExterior α r h y)) x‖ ≤
          farCost α C r m * M := by
  obtain ⟨C,hC,hv⟩ := PV.Convolution.exterior_gevrey ha hu
  refine ⟨C,hC,?_⟩
  intro r hr h hp hh M hs
  let O := ContinuousLinearMap.id ℝ Point
  have hO : ∀ z, PV.radius (O z) = PV.radius z := fun _ => rfl
  refine ⟨PV.Convolution.exterior_smooth ha hr hO hh hs,
    PV.Convolution.exterior_periodic α r O hp,
    PV.Convolution.exterior_incompressible ha hr hO hh hs,?_⟩
  intro m x i
  have hm := hv m 1 zero_lt_one r hr O hO h hh M (by simpa using hs) i x
  simp only [Real.one_rpow,one_mul] at hm
  exact hm.trans_eq (by rw [farCost_eq hr]; ring)

/-- The far field can be extended without introducing divergence.
No upper bound on the radius is needed. -/
theorem masked_solenoidal (ha : 1 < α) (hu : α < 2)
    (r : ℝ) (hr : 0 < r) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
    ∀ h : Field, SmoothPeriodic h → ∀ M : ℝ, (∀ z, |h z| ≤ M) →
      ∃ V : Point → Point, ContDiff ℝ ∞ V ∧ Periodic V ∧ FourierDeriv.divergence V = 0 ∧
        (∀ x, (∀ y ∈ closedBall x (2*r), h y = h x) → V x = velocity α h x) ∧
        ∀ (w : List Bool) (x : Point),
          |differential w (fun y => (V y).1) x| ≤ C w.length * M ∧
          |differential w (fun y => (V y).2) x| ≤ C w.length * M := by
  obtain ⟨C,hC,hv⟩ := smoothExterior_gevrey ha hu
  refine ⟨farCost α C r,farCost_pos hC hr α,?_⟩
  intro h hh M hs
  obtain ⟨hV,hP,hdiv,hd⟩ := hv r hr h hh.2 hh.1.continuous.measurable M hs
  refine ⟨smoothExterior α r h,hV,hP,hdiv,fun _ he => smoothExterior_eq ha hu hr hh he,
    fun w x => ?_⟩
  exact ⟨(word_le_frechet hV.fst w x).trans (hd w.length x false),
    (word_le_frechet hV.snd w x).trans (hd w.length x true)⟩

/-- At the scale of the gap between the supports, a globally smooth
periodic vector field agrees with the velocity on the required region. -/
theorem masked_velocity (ha : 1 < α) (hu : α < 2)
    (r : ℝ) (hr : 0 < r) (_hr' : r ≤ 1/100) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
    ∀ h : Field, SmoothPeriodic h → ∀ M : ℝ, 0 ≤ M → (∀ z, |h z| ≤ M) →
      ∃ V : Point → Point, ContDiff ℝ ∞ V ∧ Periodic V ∧
        (∀ x, (∀ y ∈ closedBall x (4*r), h y = 0) → V x = velocity α h x) ∧
        ∀ (w : List Bool) (x : Point),
          |differential w (fun y => (V y).1) x| ≤ C w.length * M ∧
          |differential w (fun y => (V y).2) x| ≤ C w.length * M := by
  obtain ⟨C,hC,hv⟩ := masked_solenoidal ha hu r hr
  refine ⟨C,hC,?_⟩
  intro h hh M _ hs
  obtain ⟨V,hV,hP,_,he,hd⟩ := hv h hh M hs
  refine ⟨V,hV,hP,?_,hd⟩
  intro x hx
  apply he x
  intro y hy
  exact (hx y (mem_closedBall.mpr ((mem_closedBall.mp hy).trans (by linarith)))).trans
    (hx x (mem_closedBall_self (by positivity))).symm

end GsqgSingular.OffCenter
