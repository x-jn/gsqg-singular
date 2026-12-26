/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphDuhamel
public import GsqgSingular.Horizontal.LatticeSynthesis

@[expose] public section

/-!
# Using the physical scale in the graph kernel

The floor and physical path spaces have exactly the same coefficients.
Passing to the physical polynomial scale costs at most l^(2m). The reverse
map has norm at most one, and both leave the analytic radius unchanged.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T : ℝ} (C : Clock T) (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ)

def physical : Weights (Time T) where
  ω := C.scale
  ρ := C.radius
  w := 1
  ω_pos := C.pos
  ρ_nonneg t := (C.radius_pos t).le
  w_pos _ := zero_lt_one

abbrev PhysicalPaths := Space G ∞ C.physical E m

theorem physical_one (t : Time T) : C.physical.w t = 1 := rfl

variable {E m}

theorem A_scale (t : Time T) (k : ℝ) (x : Jet E m) :
    A (C.scale t) k x ≤ C.distortion^m * A (C.floorScale t) k x := by
  rw [A, A, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (pow_le_pow_left₀ (P_nonneg (C.pos t).le k) (C.polynomial_le k t) _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ C.one_le (Nat.sub_le _ _))
    (pow_nonneg (P_nonneg (C.floor_pos t).le k) _)

theorem weight_scale (k : ℝ) (v : C(Time T, Jet E m)) :
    weight C.physical ∞ k v ≤ C.distortion^m * weight C.weights ∞ k v := by
  rw [uncapped_weight, uncapped_weight]
  refine C.physical.envelope_le _ _ (mul_nonneg (pow_nonneg C.distortion_pos.le _)
    (C.weights.envelope_nonneg _ _)) fun t => ?_
  refine (mul_le_mul_of_nonneg_left (C.A_scale t k (v t))
    (C.physical.factor_pos k t).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (C.weights.le_envelope k v t)
    (pow_nonneg C.distortion_pos.le _)

theorem weight_floor (k : ℝ) (v : C(Time T, Jet E m)) :
    weight C.weights ∞ k v ≤ weight C.physical ∞ k v := by
  rw [uncapped_weight, uncapped_weight]
  refine C.weights.envelope_le _ _ (C.physical.envelope_nonneg _ _) fun t => ?_
  exact (mul_le_mul_of_nonneg_left
    (A_mono (C.floor_pos t).le (C.floor_le t) k (v t))
    (C.weights.factor_pos k t).le).trans (C.physical.le_envelope k v t)

variable (E m)

def promote : Transform G ∞ ∞ C.weights C.physical E m m where
  symbol _ := LinearMap.id
  cost := C.distortion^m
  nonneg := pow_nonneg C.distortion_pos.le _
  bound j v := C.weight_scale (G.freq j) v

def reduce : Transform G ∞ ∞ C.physical C.weights E m m where
  symbol _ := LinearMap.id
  cost := 1
  nonneg := zero_le_one
  bound j v := by simpa only [one_mul, LinearMap.id_apply] using C.weight_floor (G.freq j) v


variable {C G E m}

def up (u : C.Paths G E m) : C.PhysicalPaths G E m := (C.promote G E m).map u

def down (u : C.PhysicalPaths G E m) : C.Paths G E m := (C.reduce G E m).map u

@[simp] theorem coeff_up (u : C.Paths G E m) (j : ℤ) : coeff (up u) j = coeff u j :=
  (C.promote G E m).coefficient u j

@[simp] theorem coeff_down (u : C.PhysicalPaths G E m) (j : ℤ) :
    coeff (down u) j = coeff u j :=
  (C.reduce G E m).coefficient u j

theorem norm_up (u : C.Paths G E m) : ‖up u‖ ≤ C.distortion^m * ‖u‖ :=
  (C.promote G E m).bound_apply u

theorem norm_down (u : C.PhysicalPaths G E m) : ‖down u‖ ≤ ‖u‖ :=
  ((C.reduce G E m).bound_apply u).trans_eq (one_mul _)

@[simp] theorem up_down (u : C.PhysicalPaths G E m) : up (down u) = u :=
  Capped.ext fun j => by rw [coeff_up, coeff_down]

@[simp] theorem down_up (u : C.Paths G E m) : down (up u) = u :=
  Capped.ext fun j => by rw [coeff_down, coeff_up]

theorem synth_up (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    synth G ∞ C.physical E m x t (up u) = synth G ∞ C.weights E m x t u := by
  rw [← (synth_hasSum (up u) x t).tsum_eq, ← (synth_hasSum u x t).tsum_eq]
  exact tsum_congr fun j => by rw [wave, wave, coeff_up]

theorem synth_down (u : C.PhysicalPaths G E m) (x : ℝ) (t : Time T) :
    synth G ∞ C.weights E m x t (down u) = synth G ∞ C.physical E m x t u := by
  rw [← synth_up, up_down]

end GsqgSingular.SlowGraph.Clock
