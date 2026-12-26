/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTracked

@[expose] public section

/-!
# A continuous choice of the exterior operator across actual joining times
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open LateIteration (Parity Tracked)
open LateGraph (Moving)
open Filter Scales FrameChain
open PreparedYoung (packetGrid spanBox rate lapse)
open PacketBudget (cap radius)
open StripTimes (q nextScale exponent)
open TrialUpdate (Trials packetRate)
open ClockContinuity (lam vel oldTime)
open scoped Real

namespace Late

universe u v

variable {ε α C c s lo hi : ℝ}

/-- The source respects the symmetry class and sends any family tracked
on a compact set to a family tracked on that same set. This definition
does not make any continuity assumption on the source itself. -/
def Preserves {X : Type u} [TopologicalSpace X] (Q : X → Moving)
    (ε C H l : ℝ) (m : ℕ)
    (e : ∀ z, Graph (Q z).W ε C H l m → Graph (Q z).W ε C H l m) : Prop :=
  (∀ z u, ‖plain (Q z).W ε C H l m u‖ ≤ 1/32 →
    Parity (-1) u → Parity 1 (e z u)) ∧
  ∀ (I : Set ℝ) [CompactSpace I]
    (v : ∀ z, Graph (Q z).W ε C H l m),
      Tracked I (Q:=Q) v →
      (∀ z, ‖plain (Q z).W ε C H l m (v z)‖ ≤ 1/32) →
      (∀ z, Parity (-1) (v z)) → Tracked I (Q:=Q) (fun z => e z (v z))


/-- The common comparison operator is constructed at zero analytic
radius. Its threshold is independent of both the time set and Q. -/
theorem tracked_trials (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hC : 1 ≤ C) (hl : 0 < lo) (he : 0 < ε) (he' : ε ≤ 1/10)
    (Cₘ A : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C → Stage b), FrameChain.Family y →
    ∀ s : ℝ, (∀ z, (y z).admissible c C s i) →
      let l := Scales.L b i
      let X := Trials Ω α b δ c C
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      ∀ ρ ∈ Icc 0 (q l), ∀ (σ : X → spanBox l → Icc 0 (T b))
        (L U : X → spanBox l → ℝ), Clocks lo ρ A l σ L U →
      ∀ (Q : X → Moving) (hq : ∀ z, (Q z).Q = q l),
      Continuous (fun z => (Q z).a) →
      ∀ (D : ℝ) (g : ∀ z, X → Graph (Q z).W ε Cₘ C l m → Graph (Q z).W ε Cₘ C l m),
        (∀ z, let ι := embed (Q z) (hq z)
          MovingEstimates (Q z) ε α Cₘ C l D m a
            (restrict ι σ) (restrict ι L) (restrict ι U) (g z)) →
        Preserves Q ε Cₘ C l m (fun z => g z z) := by
  filter_upwards [scaled ha hu hc hC hl (zero_le_one.trans hC) he he' Cₘ A m] with b hp
  intro δ hδ Ω B n i y hy s had l X a ρ hρ σ L U hcl Q hq hs D g hg
  refine ⟨fun z u h₀ hr => (hg z).parity z h₀ hr,?_⟩
  intro I _ v hv h₀ hr
  rcases isEmpty_or_nonempty I with hi|hi
  · have heq : (fun z => LateIteration.pad I (g z z (v z))) = fun _ => 0 := by
      funext z
      exact Capped.ext fun _ => ContinuousMap.ext fun t => (hi.false t).elim
    unfold Tracked
    rw [heq]
    exact continuous_const
  obtain ⟨f,hf⟩ := hp δ hδ Ω B n i y hy s had I (LateIteration.uniform I)
    (fun _ => rfl) (fun _ => le_rfl) ρ hρ (fun _ => hρ.1) _ _ _ (hcl.extend I hq hs)
  exact tracked I hq hg hf he he' v hv h₀ hr


set_option maxHeartbeats 2100000 in
/-- A single family of true-clock maps. The choice precedes the input
graph and every choice of common time window used to test convergence. -/
theorem tracked_transition (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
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
      let v := vel α G F
      let D := Real.exp (-(7*r*nextScale l))
      let start := T b-s*l^40/H b i
      ∃ (hL : 1 ≤ nextScale l), 1 ≤ q l ∧
      ∀ f, ∀ hf : f ∈ Icc lo hi, ∃ (t : X → ℝ) (σ : X → spanBox l → Icc 0 (T b)),
        (∀ z, t z ∈ Ioo start (T b) ∧ lam f F z (t z) = q l ^ exponent α ∧
          ∀ r ∈ Icc start (T b), lam f F z r = q l ^ exponent α → r = t z) ∧
        ClockContinuity.Coefficients α G f (q l) F (fun z => (y z).ref) t ∧
        (∀ z r, (σ z r : ℝ) = oldTime α G F t z r) ∧
        Clocks lo (f/16) (exponent α) l σ (rate α G f l F t) (lapse α G l F t) ∧
        ∃ hj : ∀ z, TimeChange.Late (t z) (T b) α C l (q l)
          (FirstScale.duration r f (nextScale l)) f (F z).g
          (y z).ref (TimeChange.transverse (F z)) (v z),
        ∀ (Γ J K : ℝ) (hΓ : 1 ≤ Γ) (hJ : 1 ≤ J) (hK : 1 ≤ K),
          J ≤ q l ^ A → K ≤ q l ^ A →
          let hr := (TrialUpdate.packetRate_bounds (zero_lt_one.trans ha) hc).1
          let Q := fun z => window (hj z) (hl.trans_le hf.1) hL hr hΓ hJ hK
          ∃ g : ∀ z, X → Graph (Q z).W ε Cₘ C l m → Graph (Q z).W ε Cₘ C l m,
            Preserves Q ε Cₘ C l m (fun z => g z z) ∧
            ∀ z, let ι := embed (Q z) (l:=l) rfl
              MovingEstimates (Q z) ε α Cₘ C l D m a
                (restrict ι σ) (restrict ι (rate α G f l F t))
                (restrict ι (lapse α G l F t)) (g z) ∧
              OnBall.{0,v} (Q z) ε α Cₘ C l E m (g z) ∧
              ∀ u, ‖plain (Q z).W ε Cₘ C l m u‖ ≤ 1/32 →
                Hermitian u → Hermitian (g z z u) ∧
              ∀ s : (Q z).Time, let τ := TimeChange.physical (t z) (T b) (v z) s
                TimeChange.clock (T b) (v z) τ = s ∧
                0 < v z τ ∧ 0 < lam f F z τ ∧
                ∀ (x : ℝ) (y : domain ε), |x| ≤ π*(packetGrid C l).N →
                  field (g z z u) s (x,y) = (v z τ)⁻¹ *
                    PreparedYoung.potential α (radius α 20 l) (a z τ)
                      (x / lam f F z τ,y.val + field u s (x,y)) := by

  filter_upwards [transition.{v} ha hu hc hC hs hs' hl hh he he' Cₘ E m A,
    tracked_trials ha hu hc hC hl he he' Cₘ (exponent α) m,
    eventually_all_L (StripTimes.tendsto_q.eventually_ge_atTop hi)] with b hp hc' hq
  intro δ hδ Ω B n i y hy had l X a F G r v D start
  obtain ⟨hL,hq',ht⟩ := hp δ hδ Ω B n i y hy had
  refine ⟨hL,hq',?_⟩
  intro f hf
  obtain ⟨t,σ,ht',hw,hσ,hcl,hj,hw'⟩ := ht f hf
  refine ⟨t,σ,ht',hw,hσ,hcl,hj,?_⟩
  intro Γ J K hΓ hJ hK hJ' hK' hr Q
  choose g hg using fun z =>
    hw'.field_joined z (hσ z) (hj z) (hl.trans_le hf.1) hL hr hΓ hJ hK hJ' hK'
  have h₀ := hl.trans_le hf.1
  have h₁ : f ≤ q l := hf.2.trans (hq i)
  have h₂ : f/16 ∈ Icc 0 (q l) := ⟨by linarith,by linarith⟩
  have h₃ : Continuous fun z => (Q z).a := hw.change.initial
  exact ⟨g,hc' δ hδ Ω B n i y hy s had (f/16) h₂ σ _ _ hcl Q
    (fun _ => rfl) h₃ D g (fun z => (hg z).1),hg⟩

end Late
end GsqgSingular.YoungStrip

