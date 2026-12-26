/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationStart
public import GsqgSingular.LateLipschitzCarrier

@[expose] public section

/-!
# A single threshold for all nonlinear right hand sides

The cutoff and inverse bounds are installed before the data. The
nonlinear estimate is applied only after proving that the initial graph
lies inside the exterior analytic disk.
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

abbrev stretchAt (A : Motion (nextScale l) (clockPower α)) :=
  A.stretch α (energyOrder α) (jetOrder α)

def chargeFactor (Z : Program w σ c₀ d H) (M : ℝ) (B : ℕ → ℝ) (l : ℝ) :=
  updateCost M (Motion.factor (B 14) (Motion.price φ α 14 Z.C)) l

def Stage (Z : Program w σ c₀ d H) (hχ : GraphKernel.Window χ)
    (M J : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ) (l : ℝ) : Prop :=
    ∀ {I : Type} [TopologicalSpace I] {W : Z.Cell l}
      {D : I → Motion (nextScale l) (clockPower α)} (v : Responses W D),
    ∀ (Bhat : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
      (E₀ E₁ : exterior D ε M J) (f : input D ε M J),
    (∀ i, ‖(D i).shearPath - Bhat i‖ ≤ epsilon l ^ 2) →
    (∀ i, ‖YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14 (f i)‖ ≤ epsilon l ^ 2) →
    (∀ i, PreparedYoung.Strong (clockAt (D i)) (stretchAt (D i))
      (14 + 1 : ℝ) (fun _ => epsilon l ^ 3) (f i)) →
    (∀ i, PreparedOld.Late.Control (clockAt (D i)) ε M J l 14 (E₀ i)) →
    Tail w σ D M J E₁ →
    Standard Z D M J B t n ∧
    (∀ i, JetBudget (stretchAt (D i)) 14 (nextScale l ^ ballPower α 14 / 128)) ∧
    (∀ i, PlainSmall (stretchAt (D i)) (f i) (1/128)) ∧
    (∀ i, PlainSmall (stretchAt (D i)) (v.x M J i) (1/128)) ∧
    ∀ i, Controlled (v.iteration hχ Bhat E₀ E₁ f i) (observation w σ 14)
      (v.initial hχ Bhat E₀ E₁ f i) (ballPower α 14) (chargeFactor Z M B l)

set_option maxHeartbeats 2200000 in
theorem stage (Z : Program w σ c₀ d H) (hχ : GraphKernel.Window χ)
    (hM : 0 < M) (hJ : 0 ≤ J) :
    ∃ (B : ℕ → ℝ) (t : ℝ) (n : ℕ), (∀ i, 0 < B i) ∧ 0 < t ∧
    ∀ᶠ l : ℝ in atTop, Start Z hχ M J l → Stage Z hχ M J B t n l := by
  obtain ⟨B,t,n,hB,ht,hr⟩ := ready w σ (by decide : 0 < 14) Z.profile hχ
    (clockPower α) Z.C (energyOrder α) (jetOrder α) hJ hM
  obtain ⟨T,hT⟩ := GraphKernel.signed_profileJet w.bump ((14+1)+(14+1)+1)
  obtain ⟨C,hC,hc⟩ := LateLipschitz.carrier (tunedRange w σ) Z.rate.1 w σ
    (by decide : 0 < 14) Z.profile hχ hT hJ hM.le (by norm_num : (0:ℝ) ≤ 1/32)
    (clockPower α) (H 15) (energyOrder α) (jetOrder α) (truncation α) (waveCost α)
    Z.D Z.nonneg
  refine ⟨B,t,n,hB,ht,?_⟩
  filter_upwards [hr hC.le Z.rate.1,hc] with l hu hl
  intro hstart I _ W D v Bhat E₀ E₁ f hb hf hs h₀ h₁
  have h (i : I) := hu (D i) (v.tuned i) (v.rate_eq i).ge
  have std : Standard Z D M J B t n := fun i => (h i).1
  have hsmall (i : I) := hl (D i) (v.tuned i) (v.rate_eq i).ge
    (Bhat i) (hb i) (v.U i) W.u (v.bounds i).1 W.size W.f W.Z
    (W.on_motion (D i) (v.freq i)).2.2.2.1 (W.on_motion (D i) (v.freq i)).1
    (W.on_motion (D i) (v.freq i)).2.1 (W.on_motion (D i) (v.freq i)).2.2.2.2
    (f i) (hs i)
  have hsize (i : I) : PlainSmall (stretchAt (D i)) (f i) (1/128) := (hsmall i).1
  have hx (i : I) : PlainSmall (stretchAt (D i)) (v.x M J i) (1/128) := (hsmall i).2.1
  refine ⟨std,fun i => (h i).2.1,hsize,hx,?_⟩
  intro i
  have he := ((hsize i).add (hx i)).mono (by norm_num : (1:ℝ)/128 + 1/128 ≤ 1/64)
  have hh := h₁ i (f i + v.x M J i) he.2
  exact (h i).2.2 (v.solver i) (action (Z := Z) hχ Bhat E₀ E₁ f i)
    (v.initial hχ Bhat E₀ E₁ f i)
    (v.initial_bound hχ Bhat E₀ E₁ f hstart std hb hf h₀ h₁ i)
    ((hsmall i).2.2 (E₀ i) (E₁ i) (h₀ i) hh)

end GsqgSingular.TrialChoice.Responses
