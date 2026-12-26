/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungRows
public import GsqgSingular.YoungStripLateMatch

@[expose] public section

/-!
# Young forcing on the true moving frame

The repeated potential is a periodization of a single compact copy.
The estimates refer to its value on the graph and to the exact
observation norm, with the observation quantified after the threshold.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 640
set_option maxHeartbeats 2200000
open Set Filter
open scoped ENNReal GsqgSingular.LateGraph.Moving

namespace GsqgSingular.PreparedYoung.Window
open FrameChain Scales
open TrialChoice (admissibleTimes)
open EarlyEnergy (Parameters)
open MovingProfile (RowFamily Timed)
open StripTimes (q exponent nextScale)
open TrialUpdate (Trials packetRate)
open Horizontal.VerticalJet (domain)
open Horizontal.Capped (Hermitian field)
open YoungStrip.Late (Graph plain Preserves repeated)
open LateGraph (Moving Observation)
open PacketBudget (radius)

universe v

structure Young (Q : Moving) (α ε C H l δ : ℝ) (m : ℕ)
    (ψ : Q.Time → Field) (ω ν : Q.Time → ℝ)
    (g : Graph Q.W ε C H l m → Graph Q.W ε C H l m) : Prop where
  analytic : ∀ u, ‖plain Q.W ε C H l m u‖ ≤ 1/32 → AnalyticAt ℂ g u
  real : ∀ u, ‖plain Q.W ε C H l m u‖ ≤ 1/32 → Hermitian u → Hermitian (g u)
  localized : ∀ u, ‖plain Q.W ε C H l m u‖ ≤ 1/32 → Hermitian u →
    Inside (radius α 30 l) (g u)
  physical : ∀ u, ‖plain Q.W ε C H l m u‖ ≤ 1/32 → Hermitian u →
    ∀ t : Q.Time, ∀ (x : ℝ) (y : domain ε),
      repeated (packetGrid H l) (ω t) (ψ t)
        (x/ω t,y.val + GraphLevel.Lattice.graph Q.interval u ((t,x),y)) =
        ν t * GraphLevel.Lattice.graph Q.interval (g u) ((t,x),y)
  bound : ∀ {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (O : Observation (domain ε) m B) u, ‖plain Q.W ε C H l m u‖ ≤ 1/64 →
      Controlled Q α l m δ O g u

theorem young (a : Parameters) {ε c τ δ : ℝ}
    (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hδ : 0 < δ) (hr : a.c ≤ 1) (hr' : a.c = packetRate a.α c) (p r m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ),
      let X := Trials W a.α b first c a.H
      ∀ (Y : X → Stage b), FrameChain.Family Y →
      ∀ (hy : ∀ x, (Y x).admissible c a.H τ i)
        {C₀ : ℝ} {k : ℕ} {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
        {F : RowFamily a b i X} (hf : F.f ∈ Icc a.lo a.hi),
      let θ := fun x => TrialYoung.movingData a.lower a.upper.le B n i x (Y x)
      ∀ (h : Timed a C₀ c τ b k i Y θ P F) (hb : admissibleTimes a c τ b),
      let Q := clock hb hy hf h hr p r
      let σ := inverse hb hy hf h hr p r
      let l := L b i
      let J := q l * H b i
      let ι := fun x => YoungStrip.Late.embed (Q x) (show (Q x).Q = q l from rfl)
      ∃ (σ' : X → spanBox l → Icc 0 (T b))
        (g : ∀ x, X → Graph (Q x).W ε a.C a.H l m → Graph (Q x).W ε a.C a.H l m),
        (∀ x s, (σ' x s:ℝ) = ClockContinuity.oldTime a.α J (fun z => (Y z).F) F.S x s) ∧
        Preserves Q ε a.C a.H l m (fun x => g x x) ∧
        ∀ x, YoungStrip.Late.MovingEstimates (Q x) ε a.α a.C a.H l
          (Real.exp (-(7*packetRate a.α c*nextScale l))) m θ
          (YoungStrip.Late.restrict (ι x) σ')
          (YoungStrip.Late.restrict (ι x) (rate a.α J F.f l (fun z => (Y z).F) F.S))
          (YoungStrip.Late.restrict (ι x) (lapse a.α J l (fun z => (Y z).F) F.S)) (g x) ∧
        Young.{v} (Q x) a.α ε a.C a.H l δ m
          (fun t => potential a.α (radius a.α 20 l) (θ x (σ x t)))
          (fun t => ((hb.motion hy hf h hr x).stretch a.α p r).lam t)
          (fun t => (Y x).speed a.α i (σ x t)) (g x x) := by
  let N := exponentCost a p r
  filter_upwards [ready a hc ht ht',
    YoungStrip.Late.match_trial.{v} a.lower a.upper hc a.strain ht ht'
      a.positive a.window he he' hδ a.C N m,
    trial_source a.lower a.upper hc a.strain a.positive a.C (exponent a.α) m,
    eventually_all_L (compact_room a.lower a.upper (exponent a.α))]
    with b hw hm hz hc' first hfirst W B n i X Y hY hy C₀ k P F hf θ h hb Q σ l J ι'
  have hx := matched hb hy hf h hr p r hw
  rw [hr'] at hx
  have hN := exponents a l p r
  obtain ⟨σ',g,hσ,hcl,hp,hg⟩ :=
    hm first hfirst W B n i Y hY hy F.f hf hN.1 hN.2 F.S Q
      (crossing hy hf h hw) (continuous_start hb hy hf h hr p r) hx

  refine ⟨σ',g,hσ,hp,fun z => ⟨(hg z).1,?_⟩⟩
  obtain ⟨hv,hu,_,hl⟩ := hg z
  have hs := (hz first hfirst W B n i Y hY τ hy).2
  let ι := YoungStrip.Late.embed (Q z) (hx z).number
  refine ⟨fun u h₁ => (hv.1 z u h₁).1,
    fun _ h₁ => hv.real z h₁,
    fun _ h₁ => LateField.supported hs (hc' i) he he' a.positive (hcl.restrict ι) hv z h₁,
    ?_,?_⟩
  · intro u h₁ h₂ t x y
    have ht : YoungStrip.Late.restrict ι σ' z t = σ z t :=
      (inverse_restrict hb hy hf h hr p r hσ z t).symm
    have heq := hv.matched_graph (y:=Y) (t:=F.S) z hl h₁ h₂ t x y
    dsimp only at heq
    rw [ht] at heq
    have hf' : TimeChange.freq F.f (T b) (Y z).F.g (σ z t) =
        ((hb.motion hy hf h hr z).stretch a.α p r).lam t := by
      rw [← h.frequency, inverse_scale]
    rw [hf'] at heq
    exact heq
  intro D _ _ O u h₁
  exact (hu O z u h₁).1

end GsqgSingular.PreparedYoung.Window
