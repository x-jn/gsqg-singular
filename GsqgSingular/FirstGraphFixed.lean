/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Selection in an equivalent norm

The equivalence constants can grow with the scale. They are used only
to take limits in the given Banach space. The contraction estimates and
the residual bound are both in the weighted quantity, with numerical
constants independent of these equivalence constants.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.FirstGraph

variable {X : Type*} [NormedAddCommGroup X]

structure Gauge (X : Type*) [NormedAddCommGroup X] where
  mass : X → ℝ
  up : ℝ
  down : ℝ
  up_nonneg : 0 ≤ up
  down_nonneg : 0 ≤ down
  nonneg : ∀ x, 0 ≤ mass x
  upper : ∀ x, mass x ≤ up * ‖x‖
  lower : ∀ x, ‖x‖ ≤ down * mass x
  triangle : ∀ x y, mass (x+y) ≤ mass x + mass y
  neg : ∀ x, mass (-x) = mass x

namespace Gauge

variable (Z : Gauge X)

@[simp] theorem zero : Z.mass 0 = 0 :=
  le_antisymm ((Z.upper _).trans_eq (by simp)) (Z.nonneg _)

theorem eq_of_nonpos {x y : X} (h : Z.mass (x-y) ≤ 0) : x = y :=
  sub_eq_zero.mp (norm_le_zero_iff.mp ((Z.lower _).trans
    (mul_nonpos_of_nonneg_of_nonpos Z.down_nonneg h)))

theorem symm (x y : X) : Z.mass (x-y) = Z.mass (y-x) := by
  rw [← Z.neg, neg_sub]

theorem sub_le (x y : X) : Z.mass x - Z.mass y ≤ Z.mass (x-y) := by
  rw [sub_le_iff_le_add]
  exact (congrArg Z.mass (sub_add_cancel x y)).symm.le.trans (Z.triangle _ _)

theorem continuous : Continuous Z.mass := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Z.up,Z.up_nonneg⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  refine (abs_le.mpr ⟨?_,Z.sub_le x y⟩).trans (Z.upper _)
  rw [neg_le, neg_sub, Z.symm x y]
  exact Z.sub_le _ _

end Gauge

/-- The set s can impose a real or odd condition. This formulation also
applies with s = univ when estimates are proved for complex paths. -/
structure Selection (Z : Gauge X) (s : Set X) (r : ℝ) (F : X → X) : Prop where
  closed : IsClosed s
  origin : 0 ∈ s
  radius : 0 ≤ r
  stable : ∀ x ∈ s, Z.mass x ≤ r → F x ∈ s
  small : Z.mass (F 0) ≤ r/4
  contraction : ∀ x ∈ s, ∀ y ∈ s, Z.mass x ≤ r → Z.mass y ≤ r →
    Z.mass (F x - F y) ≤ (1/4 : ℝ) * Z.mass (x-y)

namespace Selection

variable {Z : Gauge X} {s : Set X} {r : ℝ} {F : X → X} (h : Selection Z s r F)
include h

theorem zero_le : Z.mass 0 ≤ r := Z.zero.le.trans h.radius

theorem maps {x : X} (hx : x ∈ s) (hr : Z.mass x ≤ r) : Z.mass (F x) ≤ r := by
  have hd := h.contraction x hx 0 h.origin hr h.zero_le
  rw [sub_zero] at hd
  linarith only [Z.sub_le (F x) (F 0), hd, h.small, hr, h.radius]

theorem bounded (n : ℕ) : F^[n] 0 ∈ s ∧ Z.mass (F^[n] 0) ≤ r := by
  induction n with
  | zero => exact ⟨h.origin,h.zero_le⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨h.stable _ ih.1 ih.2,h.maps ih.1 ih.2⟩

theorem residual {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hr : Z.mass x ≤ r) (hs : Z.mass y ≤ r) (fx : F x = x) :
    Z.mass (x-y) ≤ 2 * Z.mass (F y - y) := by
  have hd := h.contraction x hx y hy hr hs
  rw [fx] at hd
  have ha := Z.triangle (x-F y) (F y - y)
  rw [sub_add_sub_cancel] at ha
  linarith only [ha,hd,Z.nonneg (x-y)]

theorem unique {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hr : Z.mass x ≤ r) (hs : Z.mass y ≤ r) (fx : F x = x) (fy : F y = y) :
    x = y := by
  have he := h.residual hx hy hr hs fx
  rw [fy,sub_self,Z.zero,mul_zero] at he
  exact Z.eq_of_nonpos he

theorem increment (n : ℕ) :
    Z.mass (F^[n] 0 - F^[n+1] 0) ≤ r * (1/4 : ℝ)^n := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,Z.symm,Function.iterate_zero_apply,sub_zero]
    exact (h.bounded 1).2
  | succ n ih =>
    obtain ⟨hx,hr⟩ := h.bounded n
    obtain ⟨hy,hs⟩ := h.bounded (n+1)
    have he := h.contraction _ hx _ hy hr hs
    rw [Function.iterate_succ_apply' _ (n+1)]
    rw [← Function.iterate_succ_apply' F n 0] at he
    rw [pow_succ', mul_left_comm r]
    exact he.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem cauchy : CauchySeq (fun n => F^[n] 0) := by
  refine cauchySeq_of_le_geometric (1/4) (Z.down*r) (by norm_num) ?_
  intro n
  rw [dist_eq_norm, mul_assoc]
  exact (Z.lower _).trans (mul_le_mul_of_nonneg_left (h.increment n) Z.down_nonneg)

variable [CompleteSpace X]

theorem converge : ∃ x ∈ s, Z.mass x ≤ r ∧ F x = x ∧
    Tendsto (fun n => F^[n] 0) atTop (𝓝 x) := by
  obtain ⟨x,ht⟩ := cauchySeq_tendsto_of_complete h.cauchy
  have hx := h.closed.mem_of_tendsto ht (Eventually.of_forall fun n => (h.bounded n).1)
  have hr := le_of_tendsto (Z.continuous.tendsto x |>.comp ht)
    (Eventually.of_forall fun n => (h.bounded n).2)
  refine ⟨x,hx,hr,?_,ht⟩
  have ht' : Tendsto (fun n => F (F^[n] 0)) atTop (𝓝 x) := by
    exact (ht.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall
      fun n => Function.iterate_succ_apply' F n 0)
  have h₁ := (Z.continuous.tendsto (F x - x)).comp (tendsto_const_nhds.sub ht')
  have h₂ := (Z.continuous.tendsto (x - x)).comp (tendsto_const_nhds.sub ht)
  have hd := le_of_tendsto_of_tendsto' h₁ (h₂.const_mul (1/4)) (fun n =>
    h.contraction x hx _ (h.bounded n).1 hr (h.bounded n).2)
  rw [sub_self,Z.zero,mul_zero] at hd
  exact Z.eq_of_nonpos hd

def solution : X := Classical.choose h.converge

theorem mem : h.solution ∈ s := (Classical.choose_spec h.converge).1

theorem bound : Z.mass h.solution ≤ r := (Classical.choose_spec h.converge).2.1

theorem fixed : F h.solution = h.solution := (Classical.choose_spec h.converge).2.2.1

theorem tendsto : Tendsto (fun n => F^[n] 0) atTop (𝓝 h.solution) :=
  (Classical.choose_spec h.converge).2.2.2

theorem fixed_le {x : X} (hx : x ∈ s) (hr : Z.mass x ≤ r) :
    Z.mass (h.solution - x) ≤ 2 * Z.mass (F x - x) :=
  h.residual h.mem hx h.bound hr h.fixed

theorem solution_le : Z.mass h.solution ≤ 2 * Z.mass (F 0) := by
  simpa using h.fixed_le h.origin h.zero_le

/-- Pointwise convergence of the step on the ball suffices at fixed scale. -/
theorem tendsto_solution {A : Type*} {l : Filter A} {f : A → X → X}
    (hf : ∀ a, Selection Z s r (f a))
    (hc : ∀ x ∈ s, Z.mass x ≤ r → Tendsto (fun a => f a x) l (𝓝 (F x))) :
    Tendsto (fun a => (hf a).solution) l (𝓝 h.solution) := by
  have ht := hc h.solution h.mem h.bound
  rw [h.fixed] at ht
  have hb := ((Z.continuous.tendsto _).comp
    (ht.sub (tendsto_const_nhds (x := h.solution)))).const_mul 2
  have hu := hb.const_mul Z.down
  rw [sub_self,Z.zero,mul_zero,mul_zero] at hu
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hu)
  intro a
  rw [dist_eq_norm]
  exact (Z.lower _).trans (mul_le_mul_of_nonneg_left
    ((hf a).fixed_le h.mem h.bound) Z.down_nonneg)

end Selection
end GsqgSingular.FirstGraph
