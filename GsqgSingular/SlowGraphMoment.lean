/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphDuhamel

@[expose] public section

/-!
# Recovering the physical moments (nl:bslow)

The reserve in the radius covers any fixed power of the physical scale,
without taking a uniform upper bound on that scale. The statement uses
the exact order of summation and time supremum in the paper.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T R : ℝ} {a : ℕ} {E : Set ℝ} [CompactSpace E] {m : ℕ} {G : Grid}
    (C : Clock T)

def Reserve (R : ℝ) (a : ℕ) : Prop :=
  ∀ t, R + a * C.scale t ≤ C.radius t

theorem reserve_of_floor (a : ℕ) {b : ℝ} (hb : ∀ t, b ≤ C.scale t)
    (h : 2*R ≤ C.unit * b) (ha : 2*a*C.distortion ≤ C.unit) : C.Reserve R a := by
  intro t
  have hR := h.trans (mul_le_mul_of_nonneg_left (C.lower_floor hb t) C.unit_pos.le)
  have hx := mul_le_mul_of_nonneg_right ha (C.floor_pos t).le
  have hy := mul_le_mul_of_nonneg_left (C.scale_le_mul_floor t)
    (show (0:ℝ) ≤ a by positivity)
  apply le_trans _ (C.base_le_radius t)
  change _ ≤ C.unit * C.floorScale t
  nlinarith only [hR,hx,hy]

theorem moment_factor (h : C.Reserve R a) (k : ℝ) (t : Time T) :
    Real.exp (R*|k|) * P (C.scale t) k ^ a ≤ C.weights.factor k t := by
  have hp : P (C.scale t) k ≤ Real.exp (C.scale t * |k|) := by
    simpa [P, add_comm] using Real.add_one_le_exp (C.scale t * |k|)
  rw [factor_eq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P_nonneg (C.pos t).le k) hp a)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← mul_assoc, ← add_mul]
  exact Real.exp_monotone (mul_le_mul_of_nonneg_right (h t) (abs_nonneg _))

def moment (R : ℝ) (a : ℕ) (k : ℝ) (v : C(Time T, Jet E m)) :=
  ⨆ t, Real.exp (R*|k|) * P (C.scale t) k ^ a * ‖v t‖

theorem moment_le (h : C.Reserve R a) (k : ℝ) (v : C(Time T, Jet E m)) (t : Time T) :
    Real.exp (R*|k|) * P (C.scale t) k ^ a * ‖v t‖ ≤
      weight C.weights ∞ k v := by
  rw [uncapped_weight]
  exact (mul_le_mul (C.moment_factor h _ _) (norm_le_A (C.floor_pos t).le _ _)
    (norm_nonneg _) (C.weights.factor_pos _ _).le).trans (C.weights.le_envelope _ _ t)


theorem moment_bound (h : C.Reserve R a) (k : ℝ) (v : C(Time T, Jet E m)) :
    C.moment R a k v ≤ weight C.weights ∞ k v := by
  let : Nonempty (Time T) := ⟨C.start⟩
  exact ciSup_le (C.moment_le h k v)

theorem moment_nonneg (h : C.Reserve R a) (k : ℝ) (v : C(Time T, Jet E m)) :
    0 ≤ C.moment R a k v := by
  have hb : BddAbove (range fun t =>
      Real.exp (R*|k|) * P (C.scale t) k ^ a * ‖v t‖) :=
    ⟨weight C.weights ∞ k v, forall_mem_range.mpr (C.moment_le h k v)⟩
  exact (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (P_nonneg (C.pos C.start).le k) a))
    (norm_nonneg _)).trans (le_ciSup hb C.start)

variable {C}

/-- The full horizontal moment is summable, independently of the lattice size. -/
theorem moment_summable (h : C.Reserve R a) (u : C.Paths G E m) :
    Summable (fun j => C.moment R a (G.freq j) (coeff u j)) :=
  Summable.of_nonneg_of_le (fun _ => C.moment_nonneg h _ _)
    (fun _ => C.moment_bound h _ _) (hasSum_weight u).summable

/-- In particular take R = 2ρ₀ and the small fixed point for u. -/
theorem physical_moment (h : C.Reserve R a) (u : C.Paths G E m) :
    (∑' j : ℤ, ⨆ t, Real.exp (R * |G.freq j|) *
      P (C.scale t) (G.freq j) ^ a * ‖coeff u j t‖) ≤ ‖u‖ :=
  hasSum_le (fun _ => C.moment_bound h _ _) (moment_summable h u).hasSum (hasSum_weight u)

end GsqgSingular.SlowGraph.Clock
