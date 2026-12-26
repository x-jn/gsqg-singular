/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierMoving

@[expose] public section

/-!
# A realization of the work norm after the physical change of time

The rate, duration and amplitude are those prescribed by the terminal
scale. Four auxiliary weights do not occur in this norm. The particular
witness below takes them equal to one. The estimate for arbitrary choices
is EveryClock.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set FirstScale
open LateGraph (Moving)
open PV.Convolution (taper)
open TimeChange (Late speed physical)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {p m : ℕ} {α ε H C A c ω l a T D : ℝ} {φ g b bstar v : ℝ → ℝ}
    {Z : Carrier.Coeff}

theorem EveryClock.realize
    (he : EveryClock l α ε H C (2*A+3) c ω m p φ Z)
    (hc : 0 < c) (hω : 0 < ω) (hL : 1 ≤ nextScale l)
    (h : Late a T α D l (q l) (duration c ω (nextScale l)) ω g b bstar v A) :
    ∃ P : Moving,
      P.a = TimeChange.clock T v a ∧ P.Q = q l ∧ P.L = nextScale l ∧ P.f = ω ∧
      P.S = duration c ω (nextScale l) ∧ P.h = growth ω (nextScale l) ∧ P.r₀ = start l ∧
      MovingCommutator P l α ε H C m p φ taper (TimeChange.freq ω T g ∘ physical a T v) Z ∧
      TrailingCommutator P l α ε H C m p φ taper (TimeChange.freq ω T g ∘ physical a T v) Z := by
  have hL₀ := zero_lt_one.trans_le hL
  have hg : 0 < growth ω (nextScale l) := div_pos hω (pow_pos hL₀ _)
  have hS : 0 < duration c ω (nextScale l) := div_pos (mul_pos hc hL₀) hg
  have ht := h.coefficients
  let P : Moving := {
    a := TimeChange.clock T v a
    Q := q l
    S := duration c ω (nextScale l)
    f := ω
    L := nextScale l
    Γ := 1
    B := 1
    η := 1
    D := 1
    r₀ := start l
    h := growth ω (nextScale l)
    start := by linarith only [(neg_le_abs _).trans ht.length]
    early := by linarith only [ht.start,hS]
    Qpos := q_pos _
    Spos := hS
    fpos := hω
    large := hL
    energy := le_rfl
    jet := le_rfl
    step := ⟨zero_lt_one,le_rfl⟩
    source := le_rfl
    rpos := Real.rpow_pos_of_pos hL₀ _
    growth := hg.le }
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,he P _ _ ht rfl le_rfl ?_⟩
  exact (mul_div_cancel₀ (c * nextScale l) hg.ne').symm.le

end GsqgSingular.PacketBudget
