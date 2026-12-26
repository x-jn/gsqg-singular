/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTrial
public import GsqgSingular.PreparedYoungStage

@[expose] public section

/-!
# The actual joined strip under the inverse clock
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped Filter Scales FrameChain
open StripTimes (q nextScale exponent)
open PreparedYoung (spanBox rate lapse)
open TrialUpdate (Trials packetRate)
open ClockContinuity (lam oldTime)

namespace Late

variable {ε α lo hi C c s : ℝ}

def restrict {X Y Z A : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (ι : C(Z,Y)) (a : X → Y → A) : X → Z → A := fun z s => a z (ι s)

theorem Clocks.restrict {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {lo ρ A l T : ℝ} {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}
    (Q : Clocks lo ρ A l τ L U) (ι : C(Z,Y)) :
    Clocks lo ρ A l (restrict ι τ) (restrict ι L) (restrict ι U) :=
  ⟨Q.time.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd)),
    Q.freq.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd)),
    Q.speed.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd)),
    fun z r => Q.bounds z (ι r)⟩

/-- All three clock components are recovered from a single crossing of
the stage frequency. The estimate is uniform down to the actual joining
time and on its constant extension to the left. -/
theorem actual (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < lo) (hh : lo ≤ hi)
    (he : 0 < ε) (he' : ε ≤ 1/10) (Cₘ : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C s i) →
      let l := L b i
      let X := Trials Ω α b δ c C
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      let F := fun z => (y z).F
      let G := q l*H b i
      let D := Real.exp (-(7 * packetRate α c * nextScale l))
      let start := T b-s*l^40/H b i
      ∀ f ∈ Icc lo hi, ∃ (t : X → ℝ) (σ : X → spanBox l → Icc 0 (T b)),
        (∀ z, t z ∈ Ioo start (T b) ∧ lam f F z (t z) = q l ^ exponent α ∧
          ∀ r ∈ Icc start (T b), lam f F z r = q l ^ exponent α → r = t z) ∧
        ClockContinuity.Coefficients α G f (q l) F (fun z => (y z).ref) t ∧
        (∀ z r, (σ z r : ℝ) = oldTime α G F t z r) ∧
        Clocks lo (f/16) (exponent α) l σ (rate α G f l F t) (lapse α G l F t) ∧
        (∀ z, TimeChange.Late (t z) (T b) α C l (q l)
          (FirstScale.duration (packetRate α c) f (nextScale l)) f (F z).g
          (y z).ref (TimeChange.transverse (F z)) (ClockContinuity.vel α G F z)) ∧
        ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
          (ι : C(Y,spanBox l)) (W : Weights Y), (∀ r, W.w r = 1) → (∀ r, W.ω r ≤ 1) →
          (∀ r, W.ρ r ≤ f/16) → ∃ g,
            Estimates W ε α Cₘ C l D m a (restrict ι σ)
              (restrict ι (rate α G f l F t)) (restrict ι (lapse α G l F t)) g := by

  have hα := zero_lt_one.trans ha
  have hr := (TrialUpdate.packetRate_bounds hα hc).1
  filter_upwards [PreparedYoung.trial_preparation ha hu hc hC hs hs' hl hh Cₘ m,
    scaled ha hu hc hC hl (zero_le_one.trans hC) he he' Cₘ (exponent α) m,
    eventually_all_L (StripTimes.tendsto_q.eventually_ge_atTop hi),
    eventually_ge_atTop 8,
    eventually_all_L (TimeChange.st_t hα hu hc hC hl hh hs hr)] with b hp hg hq hb₀ hst
  intro δ hδ Ω B n i y hy had l X a F G D start f hf
  obtain ⟨t,ht,hw,_,σ,hσ,hct,hL,hU,hb⟩ := ((hp δ hδ Ω B n i y hy had).2.2 f hf).1
  have Q : Clocks lo (f/16) (exponent α) l σ (rate α G f l F t) (lapse α G l F t) := by
    refine ⟨hct,hL,hU,fun z r => ?_⟩
    exact ⟨hf.1.trans (hb z r).1,(hb z r).2⟩
  refine ⟨t,σ,ht,hw,hσ,Q,?_,?_⟩
  · intro z
    obtain ⟨u,hu',he,_,_,_,_,hv⟩ := (hst i f hf (T b) (H b i) (y z).F (y z).ref
      (PreparedYoung.stage_data hb₀ hs.le hs' (had z))).joining
    have heq := (ht z).2.2 u ⟨hu'.1.le,hu'.2.le⟩ he
    rw [← heq]
    exact hv
  intro Y _ _ _ ι W hv hω hρ
  have h₁ : 0 < f := hl.trans_le hf.1
  have h₂ : f ≤ q l := hf.2.trans (hq i)
  have h₃ : f/16 ∈ Icc 0 (q l) := ⟨by linarith,by linarith⟩
  exact hg δ hδ Ω B n i y hy s had Y W hv hω (f/16) h₃ hρ _ _ _ (Q.restrict ι)

end Late
end GsqgSingular.YoungStrip

