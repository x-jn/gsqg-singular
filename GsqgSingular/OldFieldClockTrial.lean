/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldClock
public import GsqgSingular.PreparedOldTrialClass
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Simultaneous continuous preparations for a finite trial

The old-field projection precedes the choice of terminal frequency,
weights and graph parameters.  The same clock drives the younger
source and the projected old field.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.OldField
open Scales FrameChain Causal.Exterior
open StripTimes (q nextScale exponent width)
open LateGraph (Moving)
open PacketBudget (radius boxSize box_large radius_pos)
open ClockContinuity (lam)
open PreparedYoung (FullEstimate ClockCertificate)
open TrialUpdate (Trials packetRate)
open TrialYoung (outer movingData)

variable {α c C τ c₀ lo hi : ℝ}

/-- This is definitionally the input of the prepared old field. -/
abbrev frameInput (α C₀ l : ℝ) := Class α (width α l) C₀ (radius α 20 l) (boxSize α l)

set_option maxHeartbeats 640000 in
theorem trial_family (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hc₀ : 0 < c₀) (Cₘ : ℝ) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
      ∀ (W : ℕ → Schauder.Window) (U : ℝ) (n i : ℕ)
        (y : Trials W α b first c C → Stage b), Family y →
      (∀ z, (y z).admissible c C τ i) →
      let X := Trials W α b first c C
      let l := L b i
      let Y := fun v : X × Causal.Time (T b) =>
        outer ha hu U n i (radius α 20 l) v.1 (y v.1) v.2
      let F := fun x => (y x).F
      let J := q l * H b i
      let a := fun z => movingData ha hu.le U n i z (y z)
      ∃ P : X → Causal.Time (T b) → frameInput α C₀ l,
        Continuous (Function.uncurry P) ∧
        (∀ v u, sqError (boxSize α l) (coord (Function.uncurry P v) [])
          (coord (Function.uncurry P u) []) ≤ sqError (boxSize α l) (Y v) (Y u)) ∧
        (∀ v, Realized α (width α l) (radius α 20 l) (boxSize α l) (Y v) →
          ∀ w, EqOn (coord (Function.uncurry P v) w) (within (boxSize α l) w (Y v))
            (box (boxSize α l))) ∧
        ∀ f ∈ Icc lo hi, ∀ {Γ B D : ℝ}, 1 ≤ Γ → 1 ≤ B → 1 ≤ D →
        ∃ (t : X → ℝ) (Q : X → Moving),
          (∀ x, t x ∈ Ioo (T b-τ*l^40/H b i) (T b) ∧ lam f F x (t x) = q l ^ exponent α ∧
            ∀ s ∈ Icc (T b-τ*l^40/H b i) (T b), lam f F x s = q l ^ exponent α → s = t x) ∧
          ClockContinuity.Coefficients α J f (q l) F (fun x => (y x).ref) t ∧
          ClockCertificate α J f l (exponent α) F t ∧
          FullEstimate α J f Cₘ C l m (16*packetRate α c) F t a ∧
          Continuous (fun x => (Q x).a) ∧
          (∀ x, (Q x).Q = q l) ∧ (∀ x, (Q x).f ≤ f) ∧
          ∀ x, MovingMatch α C c₀ f Γ B D i (y x) (t x) (Q x) := by
  obtain ⟨C₀,hC₀,hp⟩ := PreparedOld.trial_class ha hu
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [moving_family ha hu hc hC ht ht' hlo hhi hc₀,
    PreparedYoung.trial_preparation ha hu hc hC ht ht' hlo hhi Cₘ m] with b hm hj
  intro first hf W U n i y hy had X l Y F J a
  obtain ⟨P,_,hL,hfix⟩ := hp hf hc (StripTimes.width_pos α l) (radius_pos α 20 l)
    (box_large ha l) W U n i y hy
  obtain ⟨_,_,h⟩ := hj first hf W U n i y hy had
  exact ⟨fun z u => P (z,u),P.continuous,hL,hfix,
    fun f hfm => hm i f hfm had (h f hfm).1⟩

end GsqgSingular.OldField
end
