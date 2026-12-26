/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariationTime

@[expose] public section

/-!
# Uniform Picard error with independently varying radii

At every parameter the contraction is in its own path norm. All these
norms dominate the unweighted norm of a single coefficient. Consequently
the fixed point depends continuously on the parameter in each coefficient.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z : Type*} [TopologicalSpace Z] {T ε r B : ℝ} {G : Grid} {m n : ℕ}
    {C : Z → Clock T} {u : ∀ z, (C z).Paths G (domain ε) m}
    {D : KernelData ε m} {ν : Z → C(Time T, ℂ)}
    {V : ∀ z, Clock.Rows (C z) G ε m} {b : Z → ℝ}

structure System (D : KernelData ε m) (ν : Z → C(Time T, ℂ))
    (V : ∀ z, Clock.Rows (C z) G ε m) (b : Z → ℝ) (r B : ℝ) (n : ℕ) : Prop where
  budget : ∀ z, Clock.Budget D (ν z) (V z) r 1 (b z)
  radius : ∀ z, (C z).Reserve 1 m
  nonneg : 0 ≤ r
  product : 2*productCost m*r ≤ 1
  degree : ∀ z, (V z).degree = n
  bound : 0 ≤ B
  rows : ∀ z i, ‖(V z).row i‖ ≤ B
  frequency : Continuous fun z => (C z).scale
  speed : Continuous ν
  force : Varies (fun z => (V z).force)
  row : ∀ i, Varies (fun z => (V z).row i)

namespace System

variable [FirstCountableTopology Z] (S : System D ν V b r B n)
include S

theorem varies_step (hu : Varies u) (hx : ∀ z, ‖u z‖ ≤ r) :
    Varies (fun z => Clock.iterate D (ν z) (V z) (u z)) := by
  have h₁ := varies_self D S.frequency S.speed S.radius S.nonneg
    (fun z => (S.budget z).distorted) hx hu
  have h₂ := varies_polynomial D.small D.upper S.radius S.nonneg S.product
    hu hx S.bound (fun z => (V z).row) S.row S.rows n
  unfold Clock.iterate Clock.step Clock.increment
  simp_rw [S.degree]
  exact S.force.primitive.add ((h₁.add h₂).duhamel S.frequency)

theorem iterates (i : ℕ) : Varies (fun z => (Clock.iterate D (ν z) (V z))^[i] 0) := by
  induction i with
  | zero => exact Varies.zero
  | succ i ih =>
    simp_rw [Function.iterate_succ_apply']
    exact S.varies_step ih (fun z => (S.budget z).contract.bounded i)

omit [FirstCountableTopology Z] in
theorem limit (j : ℤ) :
    TendstoUniformly (fun i z => coeff ((Clock.iterate D (ν z) (V z))^[i] 0) j)
      (fun z => coeff (S.budget z).solution j) atTop := by
  have ht : Tendsto (fun i : ℕ => (1/2:ℝ)^i * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).mul_const r
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with i hi z
  have he := (S.budget z).contract.estimate (S.budget z).solves.small
    (S.budget z).contract.fixed i
  rw [dist_comm,dist_eq_norm,← coeff_sub]
  exact (single_norm (C z).weights_one _ j).trans_lt (he.trans_lt hi)

theorem solution : Varies (fun z => (S.budget z).solution) :=
  fun j => (S.limit j).continuous (Eventually.of_forall fun i => S.iterates i j).frequently

end System
end GsqgSingular.SlowGraph.Parameter
