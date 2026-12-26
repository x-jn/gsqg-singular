/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateMoving
public import GsqgSingular.PropagatorJetScale

@[expose] public section

/-!
# Constructing the actual moving interval from the joining estimate
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open StripTimes (q q_pos nextScale)
open LateGraph (Moving)
open FirstScale (growth duration)
open Propagator (jetRatio jetRatio_bounds)

namespace Late

variable {a T α C f l r Γ B D : ℝ} {g b b' v : ℝ → ℝ}

theorem growth_pos (hf : 0 < f) (hl : 1 ≤ nextScale l) : 0 < growth f (nextScale l) :=
  div_pos hf (pow_pos (zero_lt_one.trans_le hl) _)

theorem duration_pos (hf : 0 < f) (hl : 1 ≤ nextScale l) (hr : 0 < r) :
    0 < duration r f (nextScale l) :=
  div_pos (mul_pos hr (zero_lt_one.trans_le hl)) (growth_pos hf hl)

theorem growth_duration (hf : 0 < f) (hl : 1 ≤ nextScale l) (r : ℝ) :
    growth f (nextScale l) * duration r f (nextScale l) = r * nextScale l := by
  rw [duration,mul_div_cancel₀ _ (growth_pos hf hl).ne']

/-- The lower endpoint is the joining clock itself. Exponents of the
energy and jet constants can be supplied after the frequency is chosen. -/
def window (h : TimeChange.Late a T α C l (q l) (duration r f (nextScale l)) f g b b' v)
    (hf : 0 < f) (hl : 1 ≤ nextScale l) (hr : 0 < r)
    (hΓ : 1 ≤ Γ) (hB : 1 ≤ B) (hD : 1 ≤ D) : Moving where
  a := TimeChange.clock T v a
  Q := q l
  S := duration r f (nextScale l)
  f := f
  L := nextScale l
  Γ := Γ
  B := B
  η := jetRatio α (nextScale l)
  D := D
  r₀ := 1 / nextScale l ^ 78
  h := growth f (nextScale l)
  start := (abs_le.mp h.coefficients.length).1
  early := by linarith only [h.coefficients.start,duration_pos hf hl hr]
  Qpos := q_pos _
  Spos := duration_pos hf hl hr
  fpos := hf
  large := hl
  energy := hΓ
  jet := hB
  step := jetRatio_bounds hl _
  source := hD
  rpos := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le hl) _)
  growth := (growth_pos hf hl).le

/-- The extension by the constant joining value disappears on the whole
interval used by the solver. -/
theorem physical {X : Type*} {u : X → ℝ → ℝ} {t : X → ℝ} (x : X)
    (h : TimeChange.Late (t x) T α C l (q l) (duration r f (nextScale l)) f g b b' (u x))
    (hf : 0 < f) (hl : 1 ≤ nextScale l) (hr : 0 < r)
    (hΓ : 1 ≤ Γ) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    let P := window h hf hl hr hΓ hB hD
    ∀ s : P.Time, ClockContinuity.inverse T u t x s = TimeChange.physical (t x) T (u x) s ∧
      TimeChange.clock T (u x) (ClockContinuity.inverse T u t x s) = s := by
  intro P s
  have hs : ClockContinuity.first T u t x ≤ s := s.property.1
  rw [ClockContinuity.inverse,ClockContinuity.extend,max_eq_left hs]
  exact ⟨rfl,h.rescale.right s.property⟩

end Late
end GsqgSingular.YoungStrip

