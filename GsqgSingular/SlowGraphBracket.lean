/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphSymmetry
public import GsqgSingular.GraphLevelTransport
public import GsqgSingular.Horizontal.GraphLevel

@[expose] public section

/-!
# The physical graph equation with shear and exterior forcing

Rows encode the finite Taylor expansion of the prescribed field and the
two shear terms. The bracket is the same one used for the transport
identity. Spatially constant subtractions disappear under the derivative.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphLevel (bracket graphPotential GraphEquation Event slice)

variable {T ε r a B : ℝ} {C : Clock T} {G : Grid} {m : ℕ}
    {κ : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {Ψ : Time T → Field} {β ν : Scalar T}
    {D : KernelData ε m} {V : Rows C G ε m} {u : C.Paths G (domain ε) m}

def complexify (ν : Scalar T) : C(Time T, ℂ) :=
  ⟨fun t => ν t, Complex.continuous_ofReal.comp ν.continuous⟩

@[simp] theorem complexify_apply (ν : Scalar T) (t : Time T) : complexify ν t = ↑(ν t) := rfl

theorem complexify_norm (ν : Scalar T) : ‖complexify ν‖ ≤ ‖ν‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  rw [complexify_apply, Complex.norm_real]
  exact ν.norm_coe_le_norm t

/-- The function in the time and space coordinates used by GraphLevel. -/
def graphPath (u : C.Paths G (domain ε) m) (z : Event) :=
  plane u (C.clip z.1.1) (z.1.2,z.2)

theorem slice_eq (u : C.Paths G (domain ε) m) (t : Time T) :
    slice (graphPath u) t = plane u t := by
  funext z
  change plane u (C.clip t) z = _
  rw [clip_val]

/-- Testable identities for the finite rows of the exterior potential. -/
structure Rows.Models (V : Rows C G ε m) (β : Scalar T) (Ψ : Time T → Field) : Prop where
  even : ∀ t, Function.Even (Ψ t)
  derivative : ∀ (t : Time T) (X : ℝ) (y : domain ε),
    HasDerivAt (fun z => (Ψ t (z,y) : ℂ))
      (evaluation G C.weights m (C.scale t*X) t y V.force) X
  composition : ∀ (t : Time T) (X : ℝ) (y : domain ε) (z : ℝ),
    (∑ i ∈ Finset.range V.degree,
      evaluation G C.weights m (C.scale t*X) t y (V.row i) * (z : ℂ)^(i+1)) =
    ((Ψ t (X,y.val+z) - Ψ t (X,y) - β t/2*((y.val+z)^2-y.val^2) : ℝ) : ℂ)

structure Kernel (D : KernelData ε m) (κ : ℝ → ℝ → ℝ) (q : ℝ → ℝ) : Prop where
  profile : D.q = fun y => (q y : ℂ)
  agrees : GraphKernel.Agrees κ D.α D.c D.χ
  odd : Function.Odd q
  symmetric : Symmetric κ


theorem bracket_even {f Ψ : Field} {ν β L : ℝ} (hk : Kernel D κ q)
    (he : Function.Even Ψ) (hf : Function.Odd f) (X y : ℝ) :
    bracket κ q L ν β f Ψ (-y) (L * -X) = bracket κ q L ν β f Ψ y (L*X) := by
  have h₁ := hk.symmetric.potential_even hk.odd hf L (L*X,y)
  have h₂ := hf (L*X,y)
  change graphPotential κ L q f (-(L*X),-y) = _ at h₁
  change f (-(L*X),-y) = _ at h₂
  rw [bracket, bracket, mul_neg, h₁, h₂, neg_div, ← neg_add, neg_sq]
  exact congrArg (_ + ·) (he ((L*X)/L,y+f (L*X,y)))

theorem bracket_dx (hk : Kernel D κ q) (hm : V.Models β Ψ)
    (hs : C.distortion^m*r ≤ 1/32) (hu : ‖u‖ ≤ r) (ho : RealOdd u)
    (ν : Scalar T) (t : Time T) (X : ℝ) (y : domain ε) :
    HasDerivAt (fun z => (bracket κ q (C.scale t) (ν t) (β t) (plane u t) (Ψ t)
        y (C.scale t * z) : ℂ))
      (speed V.force (increment D (complexify ν) V u) t (C.scale t * X) y) X := by
  let d : ℝ := ν t * graphPotential κ (C.scale t) q 0 (0,y) - β t/2 * y.val^2
  have he : (fun z => (bracket κ q (C.scale t) (ν t) (β t) (plane u t) (Ψ t)
        y (C.scale t * z) : ℂ)) =
      fun z => (Ψ t (z,y) : ℂ) + evaluation G C.weights m (C.scale t*z) t y
        (increment D (complexify ν) V u) + d := by
    funext z
    have h := increment_eval D (complexify ν) V hk.profile hk.agrees hs hu
      (plane_measurable u t) (ho.represents t) (C.scale t*z,y) y.property
    dsimp only at h
    rw [h, hm.composition, bracket, mul_div_cancel_left₀ _ (C.pos t).ne',
      complexify_apply, graphPotential_constant κ q (C.scale t) (C.scale t*z) y]
    unfold d
    push_cast
    ring
  rw [he]
  exact ((hm.derivative t X y).add (eval_dx _ t X y)).add_const _


theorem unscale_deriv {L x b : ℝ} {f : ℝ → ℝ} (hL : 0 < L)
    (h : HasDerivAt (fun s => f (L*s)) b (x/L)) : HasDerivAt f (b/L) x := by
  have hd := h.comp x ((hasDerivAt_id' x).div_const L)
  simpa only [Function.comp_def, mul_div_cancel₀ _ hL.ne', mul_one_div]
    using hd

theorem bracket_deriv (hk : Kernel D κ q) (hm : V.Models β Ψ)
    (hs : C.distortion^m*r ≤ 1/32) (hu : ‖u‖ ≤ r) (ho : RealOdd u)
    (ν : Scalar T) (t : Time T) (x : ℝ) (y : domain ε) :
    HasDerivAt (bracket κ q (C.scale t) (ν t) (β t) (plane u t) (Ψ t) y)
      ((speed V.force (increment D (complexify ν) V u) t x y).re / C.scale t) x := by
  have hd := bracket_dx hk hm hs hu ho ν t (x/C.scale t) y
  rw [mul_div_cancel₀ _ (C.pos t).ne'] at hd
  exact unscale_deriv (C.pos t) (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd)

namespace Budget
variable (h : Budget D (complexify ν) V r a B)
    (hk : Kernel D κ q) (hm : V.Models β Ψ)
include h hk hm

theorem realOdd : RealOdd h.solution := by
  refine solution_realOdd h.contract fun u ho hu t => ?_
  refine ⟨fun X y => bracket κ q (C.scale t) (ν t) (β t) (plane u t) (Ψ t)
    y (C.scale t * X), ?_, bracket_dx hk hm h.distorted hu ho ν t⟩
  exact fun X y => bracket_even hk (hm.even t) (ho.plane_odd t) X y

theorem bracket_differentiable (t : Time T) (x : ℝ) (y : domain ε) :
    DifferentiableAt ℝ
      (bracket κ q (C.scale t) (ν t) (β t) (plane h.solution t) (Ψ t) y) x :=
  (bracket_deriv hk hm h.distorted h.solves.small (h.realOdd hk hm) ν t x y).differentiableAt


theorem equation (t : Time T) {lam : ℝ → ℝ} (hl : lam t.val = C.scale t) :
    GraphEquation (Icc 0 T) ε κ q lam (graphPath h.solution) t (ν t) (β t) (Ψ t) := by
  intro x y hy
  rw [bands_eq_domain] at hy
  let z : domain ε := ⟨y,hy⟩
  have hx := bracket_deriv hk hm h.distorted h.solves.small (h.realOdd hk hm) ν t x z
  rw [hl, slice_eq]
  change HasDerivWithinAt _ (C.scale t *
    deriv (bracket κ q (C.scale t) (ν t) (β t) (plane h.solution t) (Ψ t) z) x) _ _
  rw [hx.deriv, mul_div_cancel₀ _ (C.pos t).ne']
  have hd := eval_dt V.force h.solution (increment D (complexify ν) V) x t z
  have he : step V.force (increment D (complexify ν) V) h.solution = h.solution :=
    h.contract.fixed
  rw [he] at hd
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hd).congr_of_mem
    (fun s _ => ?_) t.property
  exact plane_mem h.solution (C.clip s) x hy

omit hk hm in
theorem initial (x y : ℝ) : graphPath h.solution ((0,x),y) = 0 := by
  change plane h.solution (C.clip 0) (x,y) = _
  rw [C.clip_eq (left_mem_Icc.mpr C.time.le)]
  by_cases hy : y ∈ domain ε
  · change plane h.solution C.start (x,y) = _
    rw [plane_mem h.solution C.start x hy, eval_initial h.solves.initial, Complex.zero_re]
  · exact plane_out h.solution _ _ hy

end Budget
end GsqgSingular.SlowGraph.Clock
