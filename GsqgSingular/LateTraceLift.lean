/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceSeed
public import GsqgSingular.LateGraphTraceActual
public import GsqgSingular.LateProfileLattice
public import GsqgSingular.PropagatorCompatibility

@[expose] public section

/-!
# A physical high-order initial estimate for each chosen response

The primitive and the graph use the same mode-by-mode solution.
The bound is independent of the spatial lattice spacing.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode


open Filter LateGraph StripTimes
open Moving (moments startAt divide)
open GsqgSingular.LateProfile.Lattice (Realizes)

variable {α ε R B C K E A l : ℝ} {φ : ℝ → ℝ}
    {w : StripProfile α ε φ}
    {G : Grid} {m n : ℕ} {P : Moving}
    {X V : P.Paths G K (domain ε) m}
    {x : ℤ → Jet (domain ε) n}
    {f g : Field}

theorem moments_pos (G : Grid) (x : ℤ → Jet (domain ε) n) (j : ℤ) :
    0 ≤ moments G n x j := by unfold moments; positivity

theorem primitive_bound (h : Motion.TracePair w m V X n n B x)
    (hv : Realizes V P.left f) :
    Estimates.Bounded (Estimates.domain ε) n (4^n * B) f := by
  have h₀ : 0 ≤ ∑' j, moments G n x j := tsum_nonneg (moments_pos G x)
  exact raised_bound (X := V) (t := P.left) w.width w.thin hv
    (g := divide G x) (fun j y => congrFun (w.embed_value_eq (h.primitive j)) y)
    h.value ((le_add_of_nonneg_right h₀).trans h.bound)

theorem graph_corrector_bound (h : Motion.TracePair w m V X n n B x)
    (hx : Realizes X P.left g) :
    Estimates.Bounded (Estimates.domain ε) n (4^n * B) g := by
  have h₀ : 0 ≤ ∑' j, moments G n (divide G x) j := tsum_nonneg (moments_pos G _)
  exact raised_bound (X := X) (t := P.left) w.width w.thin hx
    (g := x) (fun j y => congrFun (w.embed_value_eq (h.original j)) y)
    h.graph ((le_add_of_nonneg_left h₀).trans h.bound)

theorem geometric_trace {d i : ℕ} {T : ℝ}
    (h : Motion.TracePair w m V X n n (q l^d * P.re * T) x)
    (hv : Realizes V P.left f) (hq : 4 ≤ q l) (ha : ((d+n:ℕ):ℝ) ≤ A)
    (ht : T ≤ (1/2:ℝ)^i) :
    Estimates.Bounded (Estimates.domain ε) n (q l^A * P.re * (1/2:ℝ)^i) f := by
  apply (primitive_bound h hv).enlarge
  have hr := P.re_pos
  have ht' := q_pos l
  rw [← mul_assoc]

  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (4:ℝ)^n * (q l^d * P.re))).trans
    (mul_le_mul_of_nonneg_right (absorb_unit hq (by norm_num) ha hr.le) (by positivity))

end GsqgSingular.LateProfile.Initial
