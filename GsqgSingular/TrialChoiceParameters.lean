/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialClosure
public import GsqgSingular.EarlyEnergy

@[expose] public section

/-! # Early energy parameters determined by one exponent and one frequency interval -/

noncomputable section
namespace GsqgSingular.TrialChoice
open EarlyEnergy (Parameters)
open TrialUpdate (packetRate packetRate_bounds)

variable {α c C lo hi V D : ℝ} {l : ℕ}

def params (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (l : ℕ) (hl : 1 ≤ l) (V D : ℝ)
    (hD : 1 ≤ D) : Parameters where
  α := α
  c := packetRate α c
  C := l
  B := 2003+4*(l:ℝ)
  V := max 3 V
  D := D
  H := C
  lo := lo
  hi := hi
  lower := ha
  upper := hu
  decay := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  mass := by exact_mod_cast hl
  slow := hD
  strain := hC
  positive := hlo
  window := hhi

theorem params_bounds (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hl : 1 ≤ l) (hD : 1 ≤ D) (V : ℝ) :
    let a := params ha hu hc hC hlo hhi l hl V D hD
    a.c ≤ 16*packetRate α c ∧ 2003+4*a.C ≤ a.B ∧ 3 ≤ a.V ∧ V ≤ a.V := by
  intro a
  refine ⟨?_,le_rfl,le_max_left _ _,le_max_right _ _⟩
  change packetRate α c ≤ _
  linarith only [(packetRate_bounds (zero_lt_one.trans ha) hc).1]

end GsqgSingular.TrialChoice
