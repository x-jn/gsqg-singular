/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateAssigned
public import GsqgSingular.YoungStripLateAligned
public import GsqgSingular.PreparedYoungForce

@[expose] public section

/-!
# The prepared young field for the old-field choice of moving interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter FrameChain Scales
open StripTimes (q nextScale exponent)
open TrialUpdate (Trials packetRate)
open PreparedYoung (spanBox rate lapse)
open PreparedYoung.LateField (Valid)
open ClockContinuity (oldTime lam)
open LateGraph (Moving)
open OldField (MovingMatch)

namespace Late

universe v

variable {ε α C c s lo hi η : ℝ}

set_option maxHeartbeats 1800000 in
/-- Use exactly the clock, crossing and window of the old-field trial.
The source allowance η, jet order m and price exponent N are all fixed
before the initial size b. The fields may be chosen independently because
their clocks agree on the entire closed joining interval. -/
theorem match_trial (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < lo) (hh : lo ≤ hi)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hη : 0 < η) (Cₘ : ℝ) (N m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (U₀ : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C s i) →
      let X := Trials Ω α b δ c C
      let l := L b i
      let a := fun z => TrialYoung.movingData ha hu.le U₀ n i z (y z)
      let F := fun z => (y z).F
      let J := q l * H b i
      let r := packetRate α c
      let start := T b - s*l^40 / H b i
      ∀ f ∈ Icc lo hi, ∀ {Γ B D : ℝ}, B ≤ q l ^ N → D ≤ q l ^ N →
      ∀ (t : X → ℝ) (Q : X → Moving),
      (∀ z, t z ∈ Ioo start (T b) ∧ lam f F z (t z) = q l ^ exponent α ∧
        ∀ u ∈ Icc start (T b), lam f F z u = q l ^ exponent α → u = t z) →
      Continuous (fun z => (Q z).a) →
      ∀ hm : ∀ z, MovingMatch α C r f Γ B D i (y z) (t z) (Q z),
      let R := rate α J f l F t
      let U := lapse α J l F t
      let ι := fun z => embed (Q z) (hm z).number
      ∃ (σ : X → spanBox l → Icc 0 (T b))
        (g : ∀ z, X → Graph (Q z).W ε Cₘ C l m → Graph (Q z).W ε Cₘ C l m),
        (∀ z v, (σ z v : ℝ) = oldTime α J F t z v) ∧
        Clocks lo (f/16) (exponent α) l σ R U ∧
        Preserves Q ε Cₘ C l m (fun z => g z z) ∧
        ∀ z, MovingEstimates (Q z) ε α Cₘ C l (Real.exp (-(7*r*nextScale l))) m a
          (restrict (ι z) σ) (restrict (ι z) R) (restrict (ι z) U) (g z) ∧
          Valid.{0,v} (Q z) ε α Cₘ C l η m (g z) ∧
          OnBall.{0,v} (Q z) ε α Cₘ C l 1 m (g z) ∧
          Aligned (Q z) α f i (y z) (t z) (restrict (ι z) σ z)
            (restrict (ι z) R z) (restrict (ι z) U z) := by
  have hr := (TrialUpdate.packetRate_bounds (zero_lt_one.trans ha) hc).1
  filter_upwards [assigned.{v} ha hu hc hC hs hs' hl hh he he' Cₘ 1 m N,
    PreparedYoung.trial_source ha hu hc hC hl Cₘ (exponent α) m,
    eventually_all_L (PreparedYoung.LateField.prices ha hu hr hη (exponent α) N m),
    eventually_all_L (source_on_ball.{0,v} (m:=m) (α:=α) hr N 1)] with b hp hz hpr hb
  intro δ hδ Ω U₀ n i y hy had X l a F J r start f hf Γ B D hB hD t Q ht hQ hm R U ι
  obtain ⟨σ,hσ,hcl,hw,htr⟩ := hp δ hδ Ω U₀ n i y hy had f hf t
    (fun z => ⟨Ioo_subset_Icc_self (ht z).1,(ht z).2.1⟩)
  have hsource := (hz δ hδ Ω U₀ n i y hy s had).2
  have h₁ (z : X) : (Q z).B ≤ q l ^ N := (hm z).constants.2.1.le.trans hB
  have h₂ (z : X) : (Q z).D ≤ q l ^ N := (hm z).constants.2.2.le.trans hD
  choose g hg using fun z =>
    PreparedYoung.LateField.select (hpr i) hsource he he' hl hcl hw (Q z)
      (hm z).number (hm z).terminal.le (hm z).amp (match_product (hm z)) (hm z).step
      (h₁ z) (h₂ z)
  refine ⟨σ,g,hσ,hcl,htr Q (fun z => (hm z).number) hQ _ g (fun z => (hg z).1),?_⟩
  intro z
  refine ⟨(hg z).1,(hg z).2,?_,matched_clock (σ:=σ) (y:=y) (t:=t) (z:=z) (hm z) (hσ z)⟩
  exact hb i (Q z) (hm z).amp (match_product (hm z)) (hm z).step (h₁ z) (h₂ z) (hg z).1

end Late
end GsqgSingular.YoungStrip

