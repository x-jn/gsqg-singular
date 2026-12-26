/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeConvergence
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# A varying summable majorant on a common weighted lattice

Coordinatewise continuity of an output together with a local pointwise
bound by the entries of a continuous input suffices for strong
continuity. The proof does not require a gap in the analytic radius.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped

variable {T Z : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace Z]
  {E : Set ℝ} [CompactSpace E] {m : ℕ} {G : Grid} {J : ℝ≥0∞} {W : Weights T}

def entry (u : Space G J W E m) (j : ℤ) :=
  weight W J (G.freq j) (coeff u j)

theorem entry_nonneg (u : Space G J W E m) (j : ℤ) : 0 ≤ entry u j := weight_nonneg ..

theorem entry_sub (u v : Space G J W E m) (j : ℤ) :
    entry (u-v) j ≤ entry u j + entry v j := by
  simp only [entry,coeff_sub,← norm_place G,map_sub]
  exact norm_sub_le _ _

theorem entry_triangle (u v : Space G J W E m) (j : ℤ) :
    entry u j ≤ entry (u-v) j + entry v j := by
  conv_lhs => rw [← sub_add_cancel u v]
  simp only [entry,coeff_add,← norm_place G,map_add]
  exact norm_add_le _ _

theorem entry_limit {v : Z → Space G J W E m} (z : Z) (j : ℤ)
    (h : Continuous (fun a => coeff (v a) j)) :
    Tendsto (fun a => entry (v a-v z) j) (𝓝 z) (𝓝 0) := by
  simp only [entry,coeff_sub,← norm_place G,map_sub]
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (((place_continuous G J W j).comp h).tendsto z)

theorem dominated_at {u v : Z → Space G J W E m} {z : Z} {C : ℝ}
    (hc : ContinuousAt u z) (hv : ∀ j, Continuous fun a => coeff (v a) j)
    (hC : 0 ≤ C) (h : ∀ᶠ a in 𝓝 z, ∀ j, entry (v a) j ≤ C * entry (u a) j) :
    ContinuousAt v z := by
  let d := fun a j => entry (v a-v z) j
  let b := fun j => 2*C * entry (u z) j
  let r := fun a j => min (d a j) (b j)
  have hb (j) : 0 ≤ b j := mul_nonneg (by positivity) (entry_nonneg _ _)
  have hs : Summable b := (hasSum_weight (u z)).summable.mul_left (2*C)
  have hr (a j) : 0 ≤ r a j := le_min (entry_nonneg (v a-v z) j) (hb j)
  have ht (j) : Tendsto (fun a => r a j) (𝓝 z) (𝓝 0) :=
    squeeze_zero (fun a => hr a j) (fun a => min_le_left _ _) (entry_limit (v := v) z j (hv j))
  have hlim := tendsto_tsum_of_dominated_convergence (f := r) (g := fun _ => 0) hs ht
    (Eventually.of_forall fun a j => by rw [Real.norm_of_nonneg (hr a j)]; exact min_le_right _ _)
  rw [tsum_zero] at hlim
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp (show Tendsto u (𝓝 z) (𝓝 (u z)) from hc)
  have hl := hlim.add (hd.const_mul C)
  rw [mul_zero,add_zero] at hl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [h] with a ha
  have hs' : Summable (r a) := Summable.of_nonneg_of_le (hr a) (fun _ => min_le_right _ _) hs
  refine hasSum_le ?_ (hasSum_weight (v a-v z))
    (hs'.hasSum.add ((hasSum_weight (u a-u z)).mul_left C))
  intro j
  change d a j ≤ r a j + C * entry (u a-u z) j
  unfold r
  rcases le_total (d a j) (b j) with he|he
  · rw [min_eq_left he]
    exact le_add_of_nonneg_right (mul_nonneg hC (entry_nonneg _ _))
  rw [min_eq_right he]
  refine (entry_sub (v a) (v z) j).trans ((add_le_add (ha j) (h.self_of_nhds j)).trans ?_)
  have ht' := mul_le_mul_of_nonneg_left (entry_triangle (u a) (u z) j) hC
  unfold b
  linarith only [ht']

end GsqgSingular.LateGraph
