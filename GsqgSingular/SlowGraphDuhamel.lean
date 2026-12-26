/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphMode
public import GsqgSingular.Horizontal.LatticeInput

@[expose] public section

/-!
# Lattice Duhamel operators without frequency cutoff

The differentiated and plain primitives act on exactly the same complete
space. For the prescribed potential one uses its already differentiated
coefficients, so a potentially large constant of integration drops out.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

theorem uncapped_weight {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} (W : Weights X) (k : ℝ)
    (v : C(X, Jet E m)) : weight W ∞ k v = W.envelope k v := by
  rw [weight_eq, Weights.envelope_eq, height_top]

namespace Clock

variable {T : ℝ} (C : Clock T) (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ)

abbrev Paths := Space G ∞ C.weights E m

/-- The operator of (nl:duhamel), indexed by every integer. -/
def differentiated : Transform G ∞ ∞ C.weights C.weights E m m where
  symbol j := C.accumulate (C.multiplier (G.freq j))
  cost := C.cost
  nonneg := C.cost_pos.le
  bound j v := by
    rw [uncapped_weight, uncapped_weight]
    exact C.derivative_bound _ _

/-- The plain time integral, used on the differentiated base forcing. -/
def plain : Transform G ∞ ∞ C.weights C.weights E m m where
  symbol _ := C.accumulate 1
  cost := T
  nonneg := C.time.le
  bound j v := by
    rw [uncapped_weight, uncapped_weight]
    exact C.plain_bound _ _

def duhamel : C.Paths G E m →L[ℂ] C.Paths G E m := (C.differentiated G E m).map

def primitive : C.Paths G E m →L[ℂ] C.Paths G E m := (C.plain G E m).map

theorem norm_duhamel : ‖C.duhamel G E m‖ ≤ C.distortion / C.unit * T :=
  (C.differentiated G E m).norm_map

theorem norm_primitive : ‖C.primitive G E m‖ ≤ T := (C.plain G E m).norm_map

variable {C G E m}

theorem duhamel_bound (u : C.Paths G E m) :
    ‖C.duhamel G E m u‖ ≤ C.cost * ‖u‖ :=
  (C.differentiated G E m).bound_apply u

theorem primitive_bound (u : C.Paths G E m) :
    ‖C.primitive G E m u‖ ≤ T * ‖u‖ :=
  (C.plain G E m).bound_apply u

theorem duhamel_coeff (u : C.Paths G E m) (j : ℤ) :
    coeff (C.duhamel G E m u) j = C.accumulate (C.multiplier (G.freq j)) (coeff u j) :=
  (C.differentiated G E m).coefficient u j

theorem primitive_coeff (u : C.Paths G E m) (j : ℤ) :
    coeff (C.primitive G E m u) j = C.accumulate 1 (coeff u j) :=
  (C.plain G E m).coefficient u j

theorem duhamel_eq (u : C.Paths G E m) (j : ℤ) (t : Time T) :
    coeff (C.duhamel G E m u) j t = ∫ s in (0:ℝ)..t.val,
      (Complex.I * ↑(C.scale (C.clip s) * G.freq j)) • coeff u j (C.clip s) := by
  rw [duhamel_coeff, accumulate_eq]
  rfl

theorem primitive_eq (u : C.Paths G E m) (j : ℤ) (t : Time T) :
    coeff (C.primitive G E m u) j t =
      ∫ s in (0:ℝ)..t.val, coeff u j (C.clip s) := by
  rw [primitive_coeff, accumulate_eq]
  simp only [one_apply, one_smul]

@[simp] theorem duhamel_zero_mode (u : C.Paths G E m) :
    coeff (C.duhamel G E m u) 0 = 0 := by
  refine ContinuousMap.ext fun t => ?_
  simp [duhamel_eq]

theorem duhamel_derivative (u : C.Paths G E m) (j : ℤ) (t : Time T) :
    HasDerivWithinAt (fun s => coeff (C.duhamel G E m u) j (C.clip s))
      ((Complex.I * ↑(C.scale t * G.freq j)) • coeff u j t) (Icc 0 T) t.val := by
  rw [duhamel_coeff]
  exact C.accumulate_derivative (C.multiplier (G.freq j)) (coeff u j) t

theorem primitive_derivative (u : C.Paths G E m) (j : ℤ) (t : Time T) :
    HasDerivWithinAt (fun s => coeff (C.primitive G E m u) j (C.clip s))
      (coeff u j t) (Icc 0 T) t.val := by
  rw [primitive_coeff]
  simpa only [one_apply, one_smul] using
    C.accumulate_derivative 1 (coeff u j) t

/-- Differentiating a fixed point recovers the coefficient equation. -/
theorem derivative_of_eq {x f u : C.Paths G E m}
    (he : x = C.primitive G E m f + C.duhamel G E m u)
    (j : ℤ) (t : Time T) :
    HasDerivWithinAt (fun s => coeff x j (C.clip s))
      (coeff f j t + (Complex.I * ↑(C.scale t * G.freq j)) • coeff u j t)
      (Icc 0 T) t.val := by
  rw [he, coeff_add]
  exact (primitive_derivative f j t).add (duhamel_derivative u j t)

theorem initial_of_eq {x f u : C.Paths G E m}
    (he : x = C.primitive G E m f + C.duhamel G E m u) (j : ℤ) :
    coeff x j C.start = 0 := by
  rw [he, coeff_add, primitive_coeff, duhamel_coeff]
  simp only [add_apply, accumulate_initial, add_zero]

end Clock
end GsqgSingular.SlowGraph
