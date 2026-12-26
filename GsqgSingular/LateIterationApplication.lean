/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationIsolated
public import GsqgSingular.LateIterationTerminal

@[expose] public section

/-!
# A full family of finite iterations on the selected lattice

The witnesses include two distinct starting times, the full selected
family, all initial spatial jets and a nonvanishing terminal value.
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

open LateIteration.Example

def Realized (M J : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  let BH := fun i => (D i).shearPath
  let e : exterior D ε M J := fun _ _ => 0
  let f : input D ε M J := fun _ => 0
  let S := v.iteration taper_window BH e e f
  let r := v.initial taper_window BH e e f
  let rows := v.row taper_window BH e e f
  let N := rounds (mass M l)
  let P := fun i => clockAt (D i)
  Standard Z D M J B t n ∧
    (∀ i, Controlled (S i) (observation w σ 14) (r i) (ballPower α 14) (chargeFactor Z M B l)) ∧
    (∀ j ≤ N, TrackedRows (Icc (-(q l ^ 2)) 0) (Q := P) (rows j) ∧
      ∀ i, (rows j i).Reflects ∧ (rows j i).Derivatives ∧
        LateAnalytic.Safe (stretchAt (D i)) (f i + (rows j i).v)) ∧
    (∀ k, InitialJets P (k+1) (fun i => (rows N i).u) ∧
      InitialJets P k (fun i => (rows N i).v)) ∧
    ∀ i, ∀ y ∈ Band.I ε, Capped.field (rows N i).v (zeroTime (P i)) (0,y) ≤ -(d * start l) ∧
      -(d * start l) < 0

def Demonstration (Z : Program w σ c₀ d H) (M J : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ) (l : ℝ) :=
  ∃ W : Z.Cell l, ∃ A : Motion (nextScale l) (clockPower α),
    ∃ v : Responses W (Example.restrict A),
      AffineClock A ∧ (∃ i j : Starts A, (Example.restrict A i).s < (Example.restrict A j).s) ∧
      v.Realized M J B t n

set_option maxRecDepth 7000
set_option maxHeartbeats 2400000

theorem demonstrate (Z : Program w σ c₀ d H) (hd : 0 < d) (hM : 0 < M) (hJ : 0 ≤ J)
    {B : ℕ → ℝ} {t : ℝ} {n : ℕ} :
    ∀ᶠ l : ℝ in atTop, Stage Z taper_window M J B t n l → Demonstration Z M J B t n l := by
  filter_upwards [Z.at_scale,moving_inputs Z,terminal_sign Z hd hM hJ,
    trace_room w.lower w.upper hM.le hJ] with l hZ hD hsign hroom hs
  obtain ⟨hT,⟨W⟩⟩ := hZ
  obtain ⟨A,ha,hdist,⟨v⟩⟩ := hD W
  refine ⟨W,A,v,ha,hdist,?_⟩
  obtain ⟨hstd,hball,hreg⟩ := v.isolated hs
  unfold Realized
  intro BH e f S r rows N P
  refine ⟨hstd,hball,hreg,?_,?_⟩
  · exact v.all_traces taper_window BH e e f hstd hT hroom.1 hroom.2
      (fun j hj => (hreg j hj.le).1) (fun j hj i => ((hreg j hj).2 i).2.1)
  · intro i y hy
    have hp : 0 < start l := Real.rpow_pos_of_pos A.positive _
    exact ⟨hsign v BH e e f i (hball i) ((hreg N le_rfl).2 i).2.1 y hy,
      neg_lt_zero.mpr (mul_pos hd hp)⟩

end GsqgSingular.TrialChoice.Responses
