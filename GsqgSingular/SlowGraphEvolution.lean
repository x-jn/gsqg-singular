/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphSynthesis
public import GsqgSingular.SlowGraphProduct

@[expose] public section

/-!
# The differential equation after synthesis

Each summand is extended as the primitive of a clipped continuous
integrand. Termwise differentiation then gives the correct derivatives
relative to the closed time interval, including at both endpoints.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T : ℝ} {C : Clock T} {G : Grid} {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem primitive_tsum {a : ℤ → ℝ} (hs : Summable a)
    {f : ℤ → Time T → Jet E m} (hc : ∀ j, Continuous (f j))
    (hb : ∀ j t, ‖f j t‖ ≤ a j) {u : C.Paths G E m} {x : ℝ}
    (hu : ∀ j (t : Time T), wave u x t j =
      ∫ s in (0:ℝ)..t.val, f j (C.clip s)) (t : Time T) :
    HasDerivWithinAt (fun s => field u x (C.clip s)) (∑' j, f j t)
      (Icc 0 T) t.val := by
  let q := fun (j : ℤ) (s : ℝ) => f j (C.clip s)
  let H := fun j (r : ℝ) => ∫ s in (0:ℝ)..r, q j s
  have hd (j : ℤ) (s : ℝ) : HasDerivAt (H j) (q j s) s := by
    have hq : Continuous (q j) := (hc j).comp C.clip.continuous
    exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have h₀ : Summable (fun j => H j 0) := by simp [H]
  have h := hasDerivAt_tsum hs hd (fun j s => hb j (C.clip s)) h₀ t.val
  have he : (fun j => q j t.val) = fun j => f j t := by simp [q]
  rw [he] at h
  refine h.hasDerivWithinAt.congr_of_mem (fun s h' => ?_) t.property
  rw [C.clip_eq h', ← field_sum]
  exact tsum_congr (fun j => hu j ⟨s,h'⟩)

theorem dt_plain (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    HasDerivWithinAt (fun s => field (C.primitive G E m u) x (C.clip s))
      (field u x t) (Icc 0 T) t.val := by
  rw [← field_sum u]
  refine primitive_tsum (f := fun j t => wave u x t j) (amount_sum u).summable
    (fun j => (continuous_wave u j).comp (continuous_const.prodMk continuous_id))
    (fun j t => wave_bound u x t j) ?_ t
  intro j s
  rw [wave, primitive_eq]
  exact (intervalIntegral.integral_smul _ _).symm


theorem dt_differentiated (u : C.Paths G E m) (x : ℝ) (t : Time T) :
    HasDerivWithinAt (fun s => field (C.duhamel G E m u) x (C.clip s))
      (dx u x t) (Icc 0 T) t.val := by
  refine primitive_tsum (f := fun j t => dxWave u x t j)
    ((amount_sum u).summable.mul_left C.dxCost)
    (fun j => (continuous_dxWave u j).comp (continuous_const.prodMk continuous_id))
    (fun j t => dxWave_bound u x t j) ?_ t
  intro j s
  rw [wave, duhamel_eq]
  exact (intervalIntegral.integral_smul _ _).symm

theorem dt_step (F u : C.Paths G E m) (P : C.Paths G E m → C.Paths G E m)
    (x : ℝ) (t : Time T) :
    HasDerivWithinAt (fun s => field (step F P u) x (C.clip s))
      (field F x t + dx (P u) x t) (Icc 0 T) t.val := by
  simp only [step, field, map_add]
  exact (dt_plain F x t).add (dt_differentiated (P u) x t)

theorem eval_dx (u : C.Paths G E m) (t : Time T) (X : ℝ) (y : E) :
    HasDerivAt (fun w => evaluation G C.weights m (C.scale t*w) t y u)
      (coordCLM E m 0 y (dx u (C.scale t*X) t)) X :=
  ((coordCLM E m 0 y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt X
    (field_derivative u t X)

theorem eval_dt (F u : C.Paths G E m) (P : C.Paths G E m → C.Paths G E m)
    (x : ℝ) (t : Time T) (y : E) :
    HasDerivWithinAt (fun s => evaluation G C.weights m x (C.clip s) y (step F P u))
      (evaluation G C.weights m x t y F + coordCLM E m 0 y (dx (P u) x t))
      (Icc 0 T) t.val := by
  have h := ((coordCLM E m 0 y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t.val
    (dt_step F u P x t)
  rw [map_add] at h
  exact h

theorem eval_initial {u : C.Paths G E m} (h : ∀ j, coeff u j C.start = 0)
    (x : ℝ) (y : E) : evaluation G C.weights m x C.start y u = 0 := by
  have h₀ : field u x C.start = 0 := by
    rw [← field_sum]
    simp [wave, h]
  change coordCLM E m 0 y (field u x C.start) = _
  rw [h₀, map_zero]

theorem step_initial (F u : C.Paths G E m) (P : C.Paths G E m → C.Paths G E m)
    (x : ℝ) (y : E) : evaluation G C.weights m x C.start y (step F P u) = 0 :=
  eval_initial (initial_of_eq (f := F) (u := P u) rfl) x y

end GsqgSingular.SlowGraph.Clock
