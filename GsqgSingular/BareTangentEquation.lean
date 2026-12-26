/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentSeriesGeometry

@[expose] public section

/-!
# The finite expansion solves an equation with an exact residual

The residual is the corner i+j ≥ n of the nonlinear square. The
identity uses derivatives at the two time faces as well as in the interior.
-/

noncomputable section
open Set Finset
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open PV.Convolution (squareVelocity)

variable {T : ℝ} {U : Velocity} {K : Parameters} {f : Field}

def rowSource (K : Parameters) (F : ℕ → Path) : ℕ → Path
  | 0 => 0
  | i+1 => row K F i

theorem terms_rate (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (i : ℕ) (q : Icc 0 T) (x : Point) :
    HasDerivWithinAt (fun t => terms K h f i t x)
      (rowSource K (terms K h f) i q x - fderiv ℝ (terms K h f i q) x (U q x))
      (Icc 0 T) q := by
  cases i with
  | zero =>
    simp only [rowSource, Pi.zero_apply, zero_sub, terms_zero]
    exact pull_material h hu (start h) hf.1 q.property x
  | succ i =>
    have hr := row_family (i := i) (F := terms K h f) hK
      (fun j _ => (terms_family hK h hu hf j).1)
      (fun j _ => (terms_family hK h hu hf j).2)
    rw [rowSource, terms_succ]
    exact duhamel_material h hu hr q.property x

theorem profile_rate (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (n : ℕ) (q : Icc 0 T) (x : Point) :
    HasDerivWithinAt (fun t => profile K h f n t x)
      ((∑ i ∈ range n, row K (terms K h f) i q x) - fderiv ℝ (profile K h f n q) x (U q x))
      (Icc 0 T) q := by
  have hd := HasDerivWithinAt.fun_sum (u := range (n+1))
    (A := fun i t => terms K h f i t x) (fun i _ => terms_rate hK h hu hf i q x)
  simp only [profile, Finset.sum_apply]
  refine hd.congr_deriv ?_
  rw [Finset.sum_sub_distrib, derivative_sum (I := range (n+1))
      (F := fun i => terms K h f i q) (fun i _ => (terms_regular hK h hu hf i q).1),
    Finset.sum_range_succ']
  simp [rowSource]

theorem row_identity (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (n : ℕ) (q : Icc 0 T) (x : Point) :
    K.ν q * interaction K.α (K.δ q) (K.r q) (K.O q)
      (profile K h f n q) (profile K h f n q) x =
      (∑ i ∈ range n, row K (terms K h f) i q x) + remainder K (terms K h f) n q x := by
  have hreg := terms_regular hK h hu hf
  obtain ⟨_,hb,_,_,hr,_,_,hO,_⟩ := hK
  have he := congrFun (full_sum (F := fun i => terms K h f i q) (n := n)
    (K.δ q) (K.ν q) hb (hr _ q.property) (hO _ q.property)
    (fun i _ => hreg i q)) x
  rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply] at he
  exact he

/-- With ν = −a/δ^α, the advecting velocity is exactly the external
velocity plus the physical local self-induced velocity of the profile.
No scaling of a derivative is implicit. -/
theorem physical_rate (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (n : ℕ) (q : Icc 0 T) (x : Point)
    {a : ℝ} (hν : K.ν q = -(a / (K.δ q)^K.α)) :
    HasDerivWithinAt (fun t => profile K h f n t x)
      (-(fderiv ℝ (profile K h f n q) x
        (U q x + a • squareVelocity K.α (K.r q) (K.O q) (profile K h f n q) x)) -
        remainder K (terms K h f) n q x) (Icc 0 T) q := by
  have he := row_identity hK h hu hf n q x
  have hp := profile_regular hK h hu hf n q
  refine (profile_rate hK h hu hf n q x).congr_deriv ?_
  obtain ⟨ha,hb,hδ,_,hr,_,_,hO,_⟩ := hK
  rw [hν] at he
  rw [map_add, physical_interaction ha hb (hδ _ q.property) (hr _ q.property)
    (hO _ q.property) hp]
  linarith

end GsqgSingular.BareTangent
