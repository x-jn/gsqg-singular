module

public import GsqgSingular.LateGraphEnergy
public import GsqgSingular.PropagatorMass

@[expose] public section

/-! # The original energy discount and arbitrary analytic caps in ev:norm

At frequency k, use the real number height K k as the probe cap. This
retains the full exponential for K = ∞. The physical discount has a
jump. It dominates the continuous discount used in shift estimates.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Probe GraphNorm)
open scoped ENNReal

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {W : Weights T} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem probe_smul (p : Probe W E M H) (K k : ℝ) (z : ℂ) (u : C(T,Jet E M)) :
    p.value K k (z • u) = ‖z‖ * p.value K k u := by
  have hle (c : ℂ) (v : C(T,Jet E M)) :
      p.value K k (c • v) ≤ ‖c‖ * p.value K k v := by
    apply p.value_le
    intro t
    rw [Probe.point,smul_apply,map_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (p.point_le K k v t) (norm_nonneg _)
  refine le_antisymm (hle z u) ?_
  by_cases hz : z = 0
  · rw [hz,norm_zero,zero_mul]
    exact p.value_nonneg _ _ _
  have he := hle z⁻¹ (z • u)
  rw [inv_smul_smul₀ hz,norm_inv,inv_mul_eq_div] at he
  exact (le_div_iff₀' (norm_pos_iff.mpr hz)).mp he

theorem height_cap (K : ℝ≥0∞) (k : ℝ) :
    height (ENNReal.ofReal (height K k)) k = height K k := by
  rw [height_finite (height_nonneg _ _),min_eq_right (height_le _ _)]

omit [Nonempty T] in
theorem weight_cap (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (u : C(T,Jet E M)) :
    weight W (ENNReal.ofReal (height K k)) k u = weight W K k u := by
  simp only [weight_eq,height_cap]

variable (Z : GraphNorm W E M H) (K : ℝ≥0∞)

def graphMode (k : ℝ) (u : C(T,Jet E M)) :=
  energyDiscount Z.L k * Z.energy.value (height K k) k u +
    ∑ j ∈ Finset.range (M+1), (Z.jet j).value (height K k) k u

theorem mode_le_graphMode (k : ℝ) (u : C(T,Jet E M)) :
    Z.mode (height K k) k u ≤ graphMode Z K k u :=
  add_le_add (mul_le_mul_of_nonneg_right (LateGraph.discount_le Z.large k)
    (Z.energy.value_nonneg ..)) le_rfl

theorem graphMode_nonneg (k : ℝ) (u : C(T,Jet E M)) :
    0 ≤ graphMode Z K k u :=
  (Z.mode_nonneg ..).trans (mode_le_graphMode Z K k u)

theorem graphMode_bound (k : ℝ) (u : C(T,Jet E M)) :
    graphMode Z K k u ≤ Z.cost * weight W K k u := by
  rw [← weight_cap W K k u,GraphNorm.cost,add_mul,Finset.sum_mul]
  exact add_le_add ((mul_le_of_le_one_left (Z.energy.value_nonneg ..)
    (discount_bounds Z.large k).2).trans (Z.energy.value_bound ..))
      (Finset.sum_le_sum fun j _ => (Z.jet j).value_bound ..)

theorem graphMode_add (k : ℝ) (u v : C(T,Jet E M)) :
    graphMode Z K k (u+v) ≤ graphMode Z K k u + graphMode Z K k v := by
  unfold graphMode
  rw [add_add_add_comm (_ * _) (∑ j ∈ Finset.range (M+1), (Z.jet j).value (height K k) k u),
    ← mul_add,← Finset.sum_add_distrib]
  have hp := (LateGraph.discount_pos Z.large k).le.trans (LateGraph.discount_le Z.large k)
  exact add_le_add (mul_le_mul_of_nonneg_left (Z.energy.value_add ..) hp)
    (Finset.sum_le_sum fun j _ => (Z.jet j).value_add ..)

theorem graphMode_smul (k : ℝ) (z : ℂ) (u : C(T,Jet E M)) :
    graphMode Z K k (z • u) = ‖z‖ * graphMode Z K k u := by
  simp only [graphMode,probe_smul]
  rw [← Finset.mul_sum,mul_left_comm,← mul_add]

end GsqgSingular.Propagator
