/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationFrozen
public import GsqgSingular.LateIterationSource
public import GsqgSingular.LateIterationResponse
public import GsqgSingular.LateIterationReady
public import GsqgSingular.TrialChoicePrincipal
public import GsqgSingular.CarrierPrincipalParametricOrder

@[expose] public section

/-!
# The chosen primitive, displacement and rate on one cell

The scale l, the grid J and the cap parameter M are constant on the
parameter space. All powers of the window use the same primitive
chosen by the response.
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

abbrev clockAt (A : Motion (nextScale l) (clockPower α)) :=
  A.clock α (energyOrder α) (jetOrder α)

abbrev packet (A : Motion (nextScale l) (clockPower α)) (ε M J : ℝ) :=
  Packet α ε 14 (energyOrder α) (jetOrder α) A J M

abbrev input (D : I → Motion (nextScale l) (clockPower α)) (ε M J : ℝ) :=
  ∀ i, packet (D i) ε M J

abbrev exterior (D : I → Motion (nextScale l) (clockPower α)) (ε M J : ℝ) :=
  ∀ i, packet (D i) ε M J → packet (D i) ε M J

include v in
theorem tuned (i : I) :
    (D i).f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi := by
  rw [v.freq]
  exact W.freq

def u (M J : ℝ) (i : I) : packet (D i) ε M J :=
  seedU (D i) 14 (energyOrder α) (jetOrder α) J M
    (W.on_motion (D i) (v.freq i)).2.2.2.1 (W.on_motion (D i) (v.freq i)).1 (v.U i)

def x (M J : ℝ) (i : I) : packet (D i) ε M J :=
  seedV (D i) 14 (energyOrder α) (jetOrder α) J M
    (W.on_motion (D i) (v.freq i)).2.2.2.1 (W.on_motion (D i) (v.freq i)).1 (v.U i)

def velocity (M J : ℝ) (i : I) : packet (D i) ε M J :=
  seedD w (D i) 14 (energyOrder α) (jetOrder α) J M
    (W.on_motion (D i) (v.freq i)).2.2.2.1 (W.on_motion (D i) (v.freq i)).1 (v.U i)

def prediction (M J : ℝ) (i : I) (T : Moving.Stretch (clockAt (D i))) : packet (D i) ε M J :=
  linearSource w (D i) 14 (energyOrder α) (jetOrder α) J M
    (W.on_motion (D i) (v.freq i)).2.2.2.1 (W.on_motion (D i) (v.freq i)).1 (v.U i)
    (by decide) Z.profile T

variable (hχ : GraphKernel.Window χ)
  (Bhat : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
  (E₀ E₁ : exterior D ε M J) (f : input D ε M J)

def action (i : I) : packet (D i) ε M J → packet (D i) ε M J :=
  LateIteration.potential w (by decide : 0 < 14) Z.profile hχ (D i) (b := energyOrder α)
    (c := jetOrder α) (H := J) (M := M) (Bhat i) (E₀ i) (E₁ i) (f i)

def iteration (i : I) :=
  (v.solver i).scheme (by decide) Z.profile hχ J M
    (action (Z := Z) hχ Bhat E₀ E₁ f i)

def initial (i : I) :=
  (v.iteration hχ Bhat E₀ E₁ f i).initial (v.u M J i) (v.x M J i) (v.velocity M J i)

def row (j : ℕ) (i : I) :=
  (v.iteration hχ Bhat E₀ E₁ f i).run (v.initial hχ Bhat E₀ E₁ f i) j

def Standard (Z : Program w σ c₀ d H) (D : I → Motion (nextScale l) (clockPower α))
    (M J : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop :=
  ∀ i, (D i).Standard w (by decide : 0 < 14) Z.profile (energyOrder α) (jetOrder α) J M
    (Motion.price φ α 14 Z.C) B t n

variable {B t : ℝ}

theorem initial_source (i : I)
    (hb : CutBound (grid J l) (radius α 30 l) 0 14 (cap M l) (clockAt (D i)).base B t)
    (T : Moving.Stretch (clockAt (D i))) (hT : ∀ u, T.lam u = (D i).f) :
    let S := v.iteration hχ Bhat E₀ E₁ f i
    (v.initial hχ Bhat E₀ E₁ f i).f =
      LateStart.source (S.cut.act (grid J l) (cap M l)) S.N (v.x M J i) (v.prediction M J i T) :=
  seed_source w (D i) 14 (energyOrder α) (jetOrder α) J M
    (W.on_motion (D i) (v.freq i)).2.2.2.1 (W.on_motion (D i) (v.freq i)).1 (v.U i) hb
    (by decide) Z.profile (v.iteration hχ Bhat E₀ E₁ f i) rfl T hT

end GsqgSingular.TrialChoice.Responses
