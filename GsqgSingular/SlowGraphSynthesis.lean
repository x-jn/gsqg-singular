/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphSolve
public import GsqgSingular.Horizontal.LatticeSynthesis
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Physical horizontal differentiation along the slowly moving lattice

We differentiate at fixed time in the unscaled coordinate X, so the
symbol is exactly i λ k. The bounds are uniform both in X and in time.
All identities here hold in the full Banach space of compatible jets.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T : ℝ} {C : Clock T} {G : Grid} {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- Unscaled position is X = x / λ(t). -/
def field (u : C.Paths G E m) (x : ℝ) (t : Time T) :=
  synth G ∞ C.weights E m x t u

theorem field_sum (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    (∑' j, wave u x t j) = field u x t :=
  (synth_hasSum u x t).tsum_eq

def amount (u : C.Paths G E m) (j : ℤ) := weight C.weights ∞ (G.freq j) (coeff u j)

theorem amount_sum (u : C.Paths G E m) : HasSum (amount u) ‖u‖ := hasSum_weight u

theorem wave_bound (u : C.Paths G E m) (x : ℝ) (t : Time T) (j : ℤ) :
    ‖wave u x t j‖ ≤ amount u j := by
  simpa only [amount, weights_one, one_mul] using wave_le u x t j

theorem field_bound (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    ‖field u x t‖ ≤ ‖u‖ := by
  rw [← field_sum]
  simpa only [weights_one, one_mul] using wave_sum_bound u x t

theorem continuous_wave (u : C.Paths G E m) (j : ℤ) :
    Continuous (fun p : ℝ × Time T => wave u p.1 p.2 j) := by
  unfold wave phase
  exact (by fun_prop : Continuous (fun p : ℝ × Time T =>
    Complex.exp (↑(G.freq j * p.1) * Complex.I))).smul
    ((coeff u j).continuous.comp continuous_snd)

theorem continuous_field (u : C.Paths G E m) :
    Continuous (fun p : ℝ × Time T => field u p.1 p.2) := by
  simp_rw [← field_sum]
  exact continuous_tsum (continuous_wave u) (amount_sum u).summable
    (fun j p => wave_bound u p.1 p.2 j)

def dxWave (u : C.Paths G E m) (x : ℝ) (t : Time T) (j : ℤ) :=
  phase G j x • C.multiplier (G.freq j) t • coeff u j t

def dx (u : C.Paths G E m) (x : ℝ) (t : Time T) := ∑' j, dxWave u x t j

def dxCost (C : Clock T) : ℝ := C.distortion / C.unit

theorem dxCost_pos (C : Clock T) : 0 < C.dxCost :=
  div_pos C.distortion_pos C.unit_pos


theorem dx_slope (C : Clock T) (k : ℝ) (t : Time T) :
    ‖C.multiplier k t‖ ≤ C.dxCost * C.weights.factor k t := by
  rw [norm_multiplier, factor_eq]
  have h := mul_le_mul_of_nonneg_right (C.scale_le_mul_floor t) (abs_nonneg k)
  refine h.trans ?_
  calc
    _ = C.dxCost * (C.base t * |k|) := by
      change _ = C.distortion / C.unit * (C.unit * C.floorScale t * |k|)
      have := C.unit_pos
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (C.base_le_radius t) (abs_nonneg k)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) C.dxCost_pos.le

theorem dxWave_bound (u : C.Paths G E m) (x : ℝ) (t : Time T) (j : ℤ) :
    ‖dxWave u x t j‖ ≤ C.dxCost * amount u j := by
  rw [dxWave, norm_smul, phase_norm, one_mul, norm_smul, amount, uncapped_weight]
  refine (mul_le_mul (C.dx_slope (G.freq j) t)
    (norm_le_A (C.floor_pos t).le (G.freq j) (coeff u j t)) (norm_nonneg _)
    (mul_nonneg C.dxCost_pos.le (C.weights.factor_pos _ _).le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (C.weights.le_envelope _ _ _) C.dxCost_pos.le

theorem dx_sum (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    HasSum (dxWave u x t) (dx u x t) :=
  (Summable.of_norm_bounded ((amount_sum u).summable.mul_left C.dxCost)
    (dxWave_bound u x t)).hasSum

theorem dx_bound (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    ‖dx u x t‖ ≤ C.dxCost * ‖u‖ := by
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (dxWave_bound u x t)
    ((amount_sum u).summable.mul_left C.dxCost)
  exact (norm_tsum_le_tsum_norm h).trans (hasSum_le (dxWave_bound u x t) h.hasSum
    ((amount_sum u).mul_left C.dxCost))

theorem continuous_dxWave (u : C.Paths G E m) (j : ℤ) :
    Continuous (fun p : ℝ × Time T => dxWave u p.1 p.2 j) := by
  unfold dxWave phase
  exact (by fun_prop : Continuous (fun p : ℝ × Time T =>
    Complex.exp (↑(G.freq j * p.1) * Complex.I))).smul
    (((C.multiplier (G.freq j)).continuous.comp continuous_snd).smul
      ((coeff u j).continuous.comp continuous_snd))

theorem continuous_dx (u : C.Paths G E m) :
    Continuous (fun p : ℝ × Time T => dx u p.1 p.2) :=
  continuous_tsum (continuous_dxWave u) ((amount_sum u).summable.mul_left C.dxCost)
    (fun j p => dxWave_bound u p.1 p.2 j)


theorem frequency_derivative (C : Clock T) (G : Grid) (t : Time T) (j : ℤ) (X : ℝ) :
    HasDerivAt (fun w => phase G j (C.scale t * w))
      (phase G j (C.scale t * X) * C.multiplier (G.freq j) t) X := by
  have h : HasDerivAt (fun w => G.freq j * (C.scale t * w)) (C.scale t * G.freq j) X := by
    simpa only [mul_one, mul_comm (G.freq j) (C.scale t)] using
      (((hasDerivAt_id' X).const_mul (C.scale t)).const_mul (G.freq j))
  refine (h.ofReal_comp.mul_const Complex.I).cexp.congr_deriv ?_
  exact congrArg (phase G j (C.scale t * X) * ·)
    (mul_comm ((C.scale t * G.freq j : ℝ) : ℂ) Complex.I)

theorem wave_derivative (u : C.Paths G E m) (t : Time T) (j : ℤ) (X : ℝ) :
    HasDerivAt (fun w => wave u (C.scale t * w) t j)
      (dxWave u (C.scale t * X) t j) X := by
  simpa only [wave, dxWave, mul_smul] using
    (C.frequency_derivative G t j X).smul_const (coeff u j t)

theorem field_derivative (u : C.Paths G E m) (t : Time T) (X : ℝ) :
    HasDerivAt (fun w => field u (C.scale t * w) t) (dx u (C.scale t * X) t) X := by
  simp_rw [← field_sum]
  exact hasDerivAt_tsum
    (g := fun j w => wave u (C.scale t * w) t j)
    (g' := fun j w => dxWave u (C.scale t * w) t j)
    ((amount_sum u).summable.mul_left C.dxCost)
    (wave_derivative u t) (fun j w => dxWave_bound u (C.scale t * w) t j)
    (y₀ := 0) (synth_hasSum u (C.scale t * 0) t).summable X

end GsqgSingular.SlowGraph.Clock
