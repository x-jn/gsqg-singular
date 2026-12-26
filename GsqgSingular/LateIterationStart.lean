/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResponses
public import GsqgSingular.LateStartStatement
public import GsqgSingular.PreparedYoungForce

@[expose] public section

/-!
# The exact residual at the zeroth row

A valid exterior input controls every relevant center. No iteration
has to be performed before this estimate is available.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory Propagator LateIteration StripTimes PacketBudget
open Band (density)
open scoped ComplexConjugate

variable {α ε R c₀ d l M J : ℝ} {φ χ : ℝ → ℝ}
  {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  [IsProbabilityMeasure (density φ)]
  {I : Type} [TopologicalSpace I] {Z : Program w σ c₀ d H}
  {W : Z.Cell l} {D : I → Motion (nextScale l) (clockPower α)}
  (v : Responses W D)

abbrev Start (Z : Program w σ c₀ d H) (hχ : GraphKernel.Window χ) (M J l : ℝ) :=
  LateStart.InitialEstimate.{0} w (by decide : 0 < 14) Z.profile hχ (tunedRange w σ)
    (clockPower α) J M c₀ R (H 15) (energyOrder α) (jetOrder α) (waveCost α) Z.D l

def Tail (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (D : I → Motion (nextScale l) (clockPower α)) (M J : ℝ)
    (E₁ : exterior D ε M J) : Prop :=
  ∀ i x, ‖YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14 x‖ ≤ 1/64 →
    PreparedYoung.Controlled (clockAt (D i)) α l 14 (1/32) (observation w σ 14) (E₁ i) x

omit [IsProbabilityMeasure (density φ)] [TopologicalSpace I] in
theorem tail_of_valid {g : ∀ i, I → packet (D i) ε M J → packet (D i) ε M J}
    (hg : ∀ i, PreparedYoung.LateField.Valid.{0,0} (clockAt (D i)) ε α M J l (1/32) 14 (g i)) :
    Tail w σ D M J (fun i => g i i) :=
  fun i x hx => (hg i (observation w σ 14) i x hx).1

variable (hχ : GraphKernel.Window χ)
  (Bhat : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
  (E₀ E₁ : exterior D ε M J) (f : input D ε M J)

theorem initial_bound (hs : Start Z hχ M J l)
    {B : ℕ → ℝ} {t : ℝ} {n : ℕ} (std : Standard Z D M J B t n)
    (hb : ∀ i, ‖(D i).shearPath - Bhat i‖ ≤ epsilon l ^ 2)
    (hf : ∀ i, ‖YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14 (f i)‖ ≤ epsilon l ^ 2)
    (h₀ : ∀ i, PreparedOld.Late.Control (clockAt (D i)) ε M J l 14 (E₀ i))
    (h₁ : Tail w σ D M J E₁) (i : I) :
    (clockAt (D i)).Y (observation w σ 14) (v.initial hχ Bhat E₀ E₁ f i).f ≤
      nextScale l ^ (-2 * ballPower α 14) := by
  let T := LateStart.frozen (clockAt (D i)) (tunedRange w σ) (v.tuned i)
  have hw : Carrier.WaveAt α ε R 0 1 (nextScale l) R d φ w.bump (truncation α)
      Z.D Z.C₂ Z.C₁ Z.CQ (D i).f W.f W.Z := by
    rw [v.freq]
    exact W.wave
  have h := W.on_motion (D i) (v.freq i)
  rw [v.initial_source hχ Bhat E₀ E₁ f i
    ((std i).cells 14 0 (Nat.zero_le _)) T (fun _ => rfl)]
  exact hs (D i) (v.tuned i) (v.rate_eq i).ge hw h.2.2.2.1 h.1 W.u (v.U i)
    (v.bounds i).1 W.size W.zero (observation w σ 14) (Bhat i) (E₀ i) (E₁ i) (f i)
    (hb i) (hf i) (h₀ i) (h₁ i)

end GsqgSingular.TrialChoice.Responses
