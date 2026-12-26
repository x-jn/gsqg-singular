/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphProbe
public import GsqgSingular.LateGraphDiscount

@[expose] public section

/-!
# Summed moving graph norm with affine energy discount

Each component uses its own time supremum. The sum over components
precedes the sum over the full signed lattice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 580000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped PacketBudget

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K ρ k : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

structure GraphNorm (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  L : ℝ
  large : 1 ≤ L
  energy : Probe W E m H
  jet : ℕ → Probe W E m C(E,ℂ)

namespace GraphNorm
variable (Z : GraphNorm W E m H)

def mode (K k : ℝ) (v : C(T,Jet E m)) :=
  discount Z.L k * Z.energy.value K k v +
    ∑ j ∈ Finset.range (m+1), (Z.jet j).value K k v

def cost := Z.energy.cost + ∑ j ∈ Finset.range (m+1), (Z.jet j).cost

def mass (u : Space G (ENNReal.ofReal K) W E m) :=
  ∑' j, Z.mode K (G.freq j) (coeff u j)

theorem mode_nonneg (K k : ℝ) (v : C(T,Jet E m)) : 0 ≤ Z.mode K k v :=
  add_nonneg (mul_nonneg (discount_pos Z.large k).le (Z.energy.value_nonneg ..))
    (Finset.sum_nonneg fun j _ => (Z.jet j).value_nonneg ..)

theorem mode_bound (K k : ℝ) (v : C(T,Jet E m)) :
    Z.mode K k v ≤ Z.cost * weight W (ENNReal.ofReal K) k v := by
  rw [cost,add_mul,Finset.sum_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (Z.energy.value_nonneg ..) (discount_range Z.large k).2).trans
      (Z.energy.value_bound ..))
    (Finset.sum_le_sum fun j _ => (Z.jet j).value_bound ..)

theorem mode_zero (K k : ℝ) : Z.mode K k 0 = 0 := by
  simp only [mode,Probe.value_zero,mul_zero,Finset.sum_const_zero,add_zero]

theorem mode_add (K k : ℝ) (u v : C(T,Jet E m)) :
    Z.mode K k (u+v) ≤ Z.mode K k u + Z.mode K k v := by
  unfold mode
  rw [add_add_add_comm (_ * _) (∑ j ∈ Finset.range (m+1), (Z.jet j).value K k u),
    ← mul_add,← Finset.sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (Z.energy.value_add ..) (discount_pos Z.large k).le)
    (Finset.sum_le_sum fun j _ => (Z.jet j).value_add ..)

theorem mode_shift (h : Admissible W K ρ) (k ξ : ℝ) (z : ℂ) (v : C(T,Jet E m)) :
    Z.mode K (k+ξ) (z • v) ≤
      ((1+Z.L^45 * |ξ|) * (multiplier m K ρ ξ * ‖z‖)) * Z.mode K k v := by
  have hL := zero_lt_one.trans_le Z.large
  have hd := discount_shift Z.large (k+ξ) ξ
  rw [add_sub_cancel_right] at hd
  have hm : 0 ≤ multiplier m K ρ ξ * ‖z‖ := by unfold multiplier; positivity
  have hp : 1 ≤ 1+Z.L^45 * |ξ| := le_add_of_nonneg_right (by positivity)
  rw [mode,mode,mul_add,Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · refine (mul_le_mul hd (Z.energy.value_shift h k ξ z v)
      (Z.energy.value_nonneg ..) (mul_nonneg (discount_pos Z.large _).le (zero_le_one.trans hp))).trans_eq ?_
    ring
  · exact ((Z.jet j).value_shift h k ξ z v).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm hp) ((Z.jet j).value_nonneg ..))

theorem mode_hasSum {v : ℤ → C(T,Jet E m)} {w : C(T,Jet E m)}
    (hs : HasSum v w) (ht : Summable (fun n => Z.mode K k (v n))) :
    Z.mode K k w ≤ ∑' n, Z.mode K k (v n) := by
  have hd := discount_pos Z.large k
  have he : Summable (fun n => discount Z.L k * Z.energy.value K k (v n)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg hd.le (Z.energy.value_nonneg ..))
      (fun _ => le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (Z.jet j).value_nonneg ..)) ht
  have hv : Summable (fun n => Z.energy.value K k (v n)) := by
    simpa only [inv_mul_cancel_left₀ hd.ne'] using he.mul_left (discount Z.L k)⁻¹
  let J := fun j n => (Z.jet j).value K k (v n)
  have hj (j) (hj : j ∈ Finset.range (m+1)) : Summable (J j) := by
    apply Summable.of_nonneg_of_le (fun _ => (Z.jet j).value_nonneg ..) _ ht
    intro n
    exact (Finset.single_le_sum (f := fun i => J i n) (fun i _ => (Z.jet i).value_nonneg ..) hj).trans
      (le_add_of_nonneg_left (mul_nonneg hd.le (Z.energy.value_nonneg ..)))
  have hg := hasSum_sum (f := J) (s := Finset.range (m+1)) (fun j h => (hj j h).hasSum)
  have hh : HasSum (fun n => Z.mode K k (v n))
      (discount Z.L k * (∑' n, Z.energy.value K k (v n)) +
        ∑ j ∈ Finset.range (m+1), ∑' n, J j n) := (hv.hasSum.mul_left _).add hg
  rw [hh.tsum_eq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Z.energy.value_hasSum hs hv.hasSum (fun _ => le_rfl)) hd.le)
    (Finset.sum_le_sum fun j h => (Z.jet j).value_hasSum hs (hj j h).hasSum (fun _ => le_rfl))

theorem summable (u : Space G (ENNReal.ofReal K) W E m) :
    Summable (fun j => Z.mode K (G.freq j) (coeff u j)) :=
  Summable.of_nonneg_of_le (fun _ => Z.mode_nonneg ..) (fun _ => Z.mode_bound ..)
    ((hasSum_weight u).summable.mul_left Z.cost)

theorem mass_nonneg (u : Space G (ENNReal.ofReal K) W E m) : 0 ≤ Z.mass u :=
  tsum_nonneg fun _ => Z.mode_nonneg ..

theorem mass_bound (u : Space G (ENNReal.ofReal K) W E m) :
    Z.mass u ≤ Z.cost * ‖u‖ :=
  hasSum_le (fun _ => Z.mode_bound ..) (Z.summable u).hasSum ((hasSum_weight u).mul_left Z.cost)

theorem mass_add (u v : Space G (ENNReal.ofReal K) W E m) :
    Z.mass (u+v) ≤ Z.mass u + Z.mass v :=
  hasSum_le (fun j => by rw [coeff_add]; exact Z.mode_add ..)
    (Z.summable _).hasSum ((Z.summable u).hasSum.add (Z.summable v).hasSum)

end GraphNorm
end GsqgSingular.LateGraph
