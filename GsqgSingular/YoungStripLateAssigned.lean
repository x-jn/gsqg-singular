/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTrackedTrial

@[expose] public section

/-!
# Agreement at a prescribed crossing and independence of operator choices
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
open ClockContinuity (oldTime lam)
open LateGraph (Moving)

namespace Late

universe v

variable {ε α C c s lo hi : ℝ}

/-- Specify the crossing by its equation on the closed search interval.
It then agrees with the crossing used by the analytic estimate.
The final assertion applies to any selection on the moving intervals,
including a selection made before imposing symmetry or support. -/
theorem assigned (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < lo) (hh : lo ≤ hi)
    (he : 0 < ε) (he' : ε ≤ 1/10) (Cₘ E : ℝ) (m A : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C s i) →
      let l := Scales.L b i
      let X := Trials Ω α b δ c C
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      let F := fun z => (y z).F
      let G := q l * H b i
      let r := packetRate α c
      let start := T b - s*l^40 / H b i
      ∀ f ∈ Icc lo hi, ∀ t : X → ℝ,
      (∀ z, t z ∈ Icc start (T b) ∧ lam f F z (t z) = q l ^ exponent α) →
      let L := rate α G f l F t
      let U := lapse α G l F t
      ∃ σ : X → spanBox l → Icc 0 (T b),
        (∀ z v, (σ z v : ℝ) = oldTime α G F t z v) ∧
        Clocks lo (f/16) (exponent α) l σ L U ∧
        Windows.{0,v} ε α Cₘ C l r f E A m a σ L U ∧
        ∀ (Q : X → Moving) (hq : ∀ z, (Q z).Q = q l),
        Continuous (fun z => (Q z).a) →
        ∀ (D : ℝ) (g : ∀ z, X → Graph (Q z).W ε Cₘ C l m → Graph (Q z).W ε Cₘ C l m),
          (∀ z, let ι := embed (Q z) (hq z)
            MovingEstimates (Q z) ε α Cₘ C l D m a
              (restrict ι σ) (restrict ι L) (restrict ι U) (g z)) →
          Preserves Q ε Cₘ C l m (fun z => g z z) := by
  filter_upwards [transition.{v} ha hu hc hC hs hs' hl hh he he' Cₘ E m A,
    tracked_trials ha hu hc hC hl he he' Cₘ (exponent α) m,
    eventually_all_L (StripTimes.tendsto_q.eventually_ge_atTop hi)] with b hp hc' hq
  intro δ hδ Ω B n i y hy had l X a F G r start f hf t ht L U
  obtain ⟨t',σ,ht',_,hσ,hcl,_,hw⟩ := (hp δ hδ Ω B n i y hy had).2.2 f hf
  have heq : t' = t := funext fun z => ((ht' z).2.2 _ (ht z).1 (ht z).2).symm
  subst t'
  have h₀ := hl.trans_le hf.1
  have h₁ : f ≤ q l := hf.2.trans (hq i)
  have h₂ : f/16 ∈ Icc 0 (q l) := ⟨by linarith only [h₀],by linarith only [h₀,h₁]⟩
  exact ⟨σ,hσ,hcl,hw,hc' δ hδ Ω B n i y hy s had (f/16) h₂ σ L U hcl⟩

end Late
end GsqgSingular.YoungStrip

