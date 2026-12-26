/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateWindow
public import GsqgSingular.YoungStripLateRadius

@[expose] public section

/-!
# The exterior source on the selected strip, uniformly on the correction ball
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open StripTimes (q q_pos nextScale exponent)
open LateGraph (Moving)
open FirstScale (duration)
open Propagator (jetRatio)
open Filter Scales FrameChain
open PreparedYoung (spanBox rate lapse)
open TrialUpdate (Trials packetRate)
open ClockContinuity (lam oldTime)

namespace Late

universe u v

variable {ε α lo hi C c s : ℝ}

section
variable {H r l f E : ℝ} {A m : ℕ} {X : Type u} [TopologicalSpace X] {T : ℝ} {p : X → Path}
    {σ : X → spanBox l → Icc 0 T} {L U : X → spanBox l → ℝ}

/-- The estimates are required for every subinterval admissible for the
moving correction problem, including the physical one and the common
extension. The quantifier over the observation map is inside OnBall. -/
def Windows (ε α C H l r f E : ℝ) (A m : ℕ) (p : X → Path)
    (σ : X → spanBox l → Icc 0 T) (L U : X → spanBox l → ℝ) : Prop :=
  ∀ (P : Moving) (hq : P.Q = q l), P.f ≤ f →
    P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S = r * nextScale l →
    P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ A → P.D ≤ q l ^ A →
    let ι := embed P hq
    ∃ g, MovingEstimates P ε α C H l (Real.exp (-(7*r*nextScale l))) m p
      (restrict ι σ) (restrict ι L) (restrict ι U) g ∧ OnBall.{u,v} P ε α C H l E m g

/-- Evaluation on a true joining interval requires no further analytic
estimates or accommodation for a shrinking vertical jet allowance. -/
theorem Windows.joined (h : Windows.{u,v} ε α C H l r f E A m p σ L U)
    {a Γ B D : ℝ} {g b b' v : ℝ → ℝ}
    (ht : TimeChange.Late a T α H l (q l) (duration r f (nextScale l)) f g b b' v)
    (hf : 0 < f) (hl : 1 ≤ nextScale l) (hr : 0 < r)
    (hΓ : 1 ≤ Γ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hB' : B ≤ q l ^ A) (hD' : D ≤ q l ^ A) :
    let P := window ht hf hl hr hΓ hB hD
    let ι := embed P (l:=l) rfl
    ∃ g, MovingEstimates P ε α C H l (Real.exp (-(7*r*nextScale l))) m p
      (restrict ι σ) (restrict ι L) (restrict ι U) g ∧ OnBall.{u,v} P ε α C H l E m g := by
  intro P ι
  exact h P rfl le_rfl rfl (growth_duration hf hl r) rfl hB' hD'

end


/-- The threshold is fixed independently of the trial family, of the
carrier and strip indices, and of the choice of observation and time
interval. E is arbitrary. The clock and the forcing use the same join. -/
theorem transition (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < lo) (hh : lo ≤ hi)
    (he : 0 < ε) (he' : ε ≤ 1/10) (Cₘ E : ℝ) (m A : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c C s i) →
      let l := L b i
      let X := Trials Ω α b δ c C
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      let F := fun z => (y z).F
      let G := q l*H b i
      let r := packetRate α c
      let start := T b-s*l^40/H b i
      1 ≤ nextScale l ∧ 1 ≤ q l ∧
      ∀ f ∈ Icc lo hi, ∃ (t : X → ℝ) (σ : X → spanBox l → Icc 0 (T b)),
        (∀ z, t z ∈ Ioo start (T b) ∧ lam f F z (t z) = q l ^ exponent α ∧
          ∀ r ∈ Icc start (T b), lam f F z r = q l ^ exponent α → r = t z) ∧
        ClockContinuity.Coefficients α G f (q l) F (fun z => (y z).ref) t ∧
        (∀ z r, (σ z r : ℝ) = oldTime α G F t z r) ∧
        Clocks lo (f/16) (exponent α) l σ (rate α G f l F t) (lapse α G l F t) ∧
        (∀ z, TimeChange.Late (t z) (T b) α C l (q l)
          (FirstScale.duration (packetRate α c) f (nextScale l)) f (F z).g
          (y z).ref (TimeChange.transverse (F z)) (ClockContinuity.vel α G F z)) ∧
        Windows.{0,v} ε α Cₘ C l r f E A m a σ (rate α G f l F t) (lapse α G l F t) := by
  have hr := (TrialUpdate.packetRate_bounds (zero_lt_one.trans ha) hc).1
  filter_upwards [actual ha hu hc hC hs hs' hl hh he he' Cₘ m,
    eventually_all_L (PacketBudget.tendsto_next.eventually_ge_atTop 1),
    eventually_all_L (StripTimes.tendsto_q.eventually_ge_atTop 1),
    eventually_all_L (source_on_ball (m:=m) (α:=α) hr A E)] with b h hl' hq hb
  intro δ hδ Ω B n i y hy had l X a F G r start
  refine ⟨hl' i,hq i,?_⟩
  intro f hf
  obtain ⟨t,σ,ht,hw,hσ,hcl,hj,hg⟩ := h δ hδ Ω B n i y hy had f hf
  refine ⟨t,σ,ht,hw,hσ,hcl,hj,?_⟩
  intro P heq hf' h₀ hS hη hB hD ι
  obtain ⟨g,hh'⟩ := moving_of_common (P:=P) hg heq hf'
  exact ⟨g,hh',hb i P h₀ hS hη hB hD hh'⟩

end Late
end GsqgSingular.YoungStrip

