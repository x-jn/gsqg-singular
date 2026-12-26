/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyPassive

@[expose] public section

/-!
# A finite older family and one aggregated younger scalar

For a distinguished layer j, use indices 0,…,j−1 for the older
layers and index j for the entire younger scalar. All estimates are
uniform in the number of layers contributing to this last function.
-/

noncomputable section
open Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales

variable {α b C c a δ M : ℝ} {f q G : Field} {j k : ℕ} {x : Point}

theorem sum_rates (hb : 40 ≤ b) (j : ℕ) :
    ∑ k ∈ Finset.range j, H b k ≤ H b j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, H_succ]
    have hq : 2 ≤ Q b (j+1) := (by norm_num : (2:ℝ) ≤ 40).trans (large_Q hb _)
    exact (add_le_add ih le_rfl).trans
      ((two_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hq (H_pos _ _).le))

theorem exterior_cost (hb : 40 ≤ b) (hC : 0 ≤ C) (hc : 128*C ≤ c) (j : ℕ) :
    C * ∑ k ∈ Finset.range (j+1), 64 * H b k ≤ c * H b j := by
  rw [← Finset.mul_sum, Finset.sum_range_succ]
  calc
    _ ≤ C * (64 * (H b j + H b j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (sum_rates hb j) le_rfl) (by norm_num)) hC
    _ = (128*C) * H b j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (H_pos _ _).le

theorem amplitude_bound (hδ : 0 < δ) (hf : factor α a δ ≤ M) :
    a ≤ M * δ ^ α := by
  rw [factor, Real.rpow_neg hδ.le, ← div_eq_mul_inv] at hf
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hδ α)).mp hf

theorem small_radius_amplitude (hu : α ≤ 2) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf : factor α a δ ≤ 4*M) :
    a ≤ 64 * M * (δ/4)^α := by
  have hp : (4:ℝ)^α ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hu).trans_eq
      (by rw [Real.rpow_two]; norm_num)
  have he : δ ^ α = (4:ℝ)^α * (δ/4)^α := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity), show 4*(δ/4) = δ by ring]
  refine (amplitude_bound hδ hf).trans ?_
  rw [he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    ).trans_eq (by ring)

/-- At equality in the distance bound the scalar is still zero.
The support is closed and the value is obtained by an interior limit. -/
theorem zero_closed_ball (hf : Continuous f) (hδ : 0 < δ)
    (hh : ∀ y ∈ tsupport f, δ ≤ PV.radius (y-x))
    (y : Point) (hy : PV.radius (y-x) ≤ δ) : f y = 0 := by
  let p := fun s : ℝ => x + s • (y-x)
  have hc : Continuous (fun s => f (p s)) := hf.comp (by unfold p; fun_prop)
  have he : (fun s => f (p s)) =ᶠ[𝓝[<] (1:ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with s hs
    by_contra hn
    have h := hh (p s) (subset_closure hn)
    rw [show p s - x = s • (y-x) by unfold p; abel,
      PV.Convolution.radius_smul, abs_of_pos hs.1] at h
    exact (h.trans_lt ((mul_le_mul_of_nonneg_left hy hs.1.le).trans_lt
      (mul_lt_of_lt_one_left hδ hs.2))).false
  have hend : f (p 1) = 0 :=
    tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' he.symm)
  simpa [p] using hend

/-- The distinguished layer and its model agree on an open central
set. The younger support lies at distance δ/4 from its complement. -/
theorem younger_plateau {U : Set Point} (ho : IsOpen U) (he : EqOn q G U)
    (hf : Continuous f) (hδ : 0 < δ)
    (hs : ∀ x ∉ U, ∀ y ∈ tsupport f, δ/4 ≤ PV.radius (y-x))
    (hx : x ∈ tsupport (q-G)) (y : Point) (hy : PV.radius (y-x) ≤ δ/4) :
    f y = f x := by
  have h := zero_closed_ball hf (by positivity : 0 < δ/4) (hs x ((support_error ho he hx).2))
  rw [h y hy, h x (by simp [PV.radius, PV.sqLen]; positivity)]

/-- The older plateau contains both candidate supports with a
margin δ/10. A radius δ/4 used in the exterior estimate requires
constancy only up to δ/16. -/
theorem older_plateau {U : Set Point} (hδ : 0 < δ) (hc : EqOn f (fun _ => c) U)
    (hs : ∀ x ∈ tsupport q ∪ tsupport G, ∀ y ∉ U, δ/10 ≤ PV.radius (y-x))
    (hx : x ∈ tsupport (q-G)) (y : Point) (hy : PV.radius (y-x) ≤ (δ/4)/4) :
    f y = f x := by
  have hm : x ∈ tsupport q ∪ tsupport G :=
    (support_error (f := q) (g := G) isOpen_empty (fun _ h => False.elim h) hx).1
  have hw : y ∈ U := by
    by_contra hn
    linarith [hs x hm y hn]
  have hv : x ∈ U := by
    by_contra hn
    have hh := hs x hm x hn
    simp [PV.radius, PV.sqLen] at hh
    linarith
  exact (hc hw).trans (hc hv).symm

end GsqgSingular.GlobalEnergy
