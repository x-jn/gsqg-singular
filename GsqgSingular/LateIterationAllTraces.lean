/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationAccumulated
public import GsqgSingular.LateIterationShellTrace
public import GsqgSingular.LateTraceParametric
public import GsqgSingular.PreparedYoungSeed

@[expose] public section

/-!
# Initial jets of the full finite packet

At every fixed scale in the admissible range, the initial primitive and
graph of the computed packet vary continuously to every order. The
quantitative powers of q may depend on the order.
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

open Carrier.Lift.Allowance (shellPath)
open Carrier.Principal (down primitive)
open LateProfile.Lattice (realizes_field)

variable {B : ℕ → ℝ} {t : ℝ} {n : ℕ}

theorem leading_trace (M J : ℝ) (hT : Z.Trace l) (k : ℕ) :
    let P := fun i => clockAt (D i)
    let U := fun i => down (show 0+14 ≤ 15 by decide) (v.U i)
    InitialJets P k (fun i =>
      primitive (grid J l) (ENNReal.ofReal (cap M l)) (P i).W w.width w.thin (U i)) := by
  intro P U
  let V := fun i => primitive (grid J l) (ENNReal.ofReal (cap M l))
    (P i).W w.width w.thin (U i)
  have hh := (hT k).1.dependence D (energyOrder α) (jetOrder α)
    (x := W.x) (y := W.y) (fun i => by rw [v.freq]; exact W.tuned) W.unit
    (fun i => by rw [v.freq]; exact W.mode)
    (Z := v.X) v.path (U := v.U) v.lifts (u := W.u) (fun i => (v.bounds i).1)
    (F := fun i => Capped.field (V i) (P i).left) v.uniform
    (G := grid J l) (K := cap M l) (show 0+14 ≤ 15 by decide)
    (fun i => realizes_field (V i) (P i).left)
  constructor
  · intro i
    have ht := (hT k).1.of_clock (D i) (energyOrder α) (jetOrder α)
      (x := W.x) (y := W.y) (by rw [v.freq]; exact W.tuned) W.unit
      (by rw [v.freq]; exact W.mode) (v.path i) (v.lifts i) (v.bounds i).1 le_rfl
      (show 0+14 ≤ 15 by decide) (G := grid J l) (K := ENNReal.ofReal (cap M l))
      (W := (P i).W) (realizes_field (V i) (P i).left)
    exact ⟨_,ht.truncate (by unfold EarlyEnergy.order; omega)⟩
  intro i
  obtain ⟨d,hd,hi,h⟩ := hh.2 i
  exact ⟨d,hd,hi,fun y => (h y).truncate (by unfold EarlyEnergy.order; omega)⟩

set_option maxHeartbeats 1500000 in
theorem seed_trace (s : Standard Z D M J B t n) (hT : Z.Trace l)
    (hΔ : 1 ≤ radius α 30 l)
    (hr : LateProfile.Primitive.radius (radius α 30 l) 0 < (grid J l).period / 2)
    (k : ℕ) : InitialJets (fun i => clockAt (D i)) k (v.u M J) := by
  let P := fun i => clockAt (D i)
  let G := grid J l
  let K := cap M l
  let R := fun i => W.on_motion (D i) (v.freq i)
  let Y := fun i => shellPath (P i) G K 14 ((R i).2.2.2.1.prim_regular (R i).1)
  refine InitialJets.carrier (U := Y) (p := truncation α)
    (v.leading_trace M J hT k) w.width hΔ hr
    (fun i => (s i).cells 14 0 (Nat.zero_le _)) (cap_nonneg M l) ?_
  intro j _
  obtain ⟨hw,_,_,_,_,_,_,_,_,hsol,_,_⟩ := W.wave
  have hsame (i : I) : Y i j = shellPath (P i) G K 14 (hsol.prim_regular hw) j := by
    refine PreparedYoung.Packet.shell_congr (P i) G K 14
      ((R i).2.2.2.1.prim_regular (R i).1) (hsol.prim_regular hw) j ?_
    rw [v.freq i]
  rw [funext hsame]
  have hh : Continuous (fun i => (P i).h) := by
    have h : (fun i => (P i).h) = fun _ : I => FirstScale.growth W.l (nextScale l) :=
      funext fun i => congrArg (fun z => FirstScale.growth z (nextScale l)) (v.freq i)
    rw [h]
    exact continuous_const
  have hm : Continuous (fun i => (P i).r (P i).a) :=
    (continuous_const (y := 1 / nextScale l ^ 78)).mul
      (Real.continuous_exp.comp (hh.mul v.starts))
  exact InitialJets.shell P G K 14 k (hsol.prim_regular hw) j w.width w.thin
    (a := -(q l ^ 2)) v.params.start hm

variable (hχ : GraphKernel.Window χ)
  (Bhat : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
  (E₀ E₁ : exterior D ε M J) (f : input D ε M J)

theorem all_traces (s : Standard Z D M J B t n) (hT : Z.Trace l)
    (hΔ : 1 ≤ radius α 30 l)
    (hr : LateProfile.Primitive.radius (radius α 30 l) (rounds (mass M l)) <
      (grid J l).period / 2)
    (h : ∀ j < rounds (mass M l),
      TrackedRows (Icc (-(q l ^ 2)) 0) (Q := fun i => clockAt (D i))
        (v.row hχ Bhat E₀ E₁ f j))
    (hd : ∀ j ≤ rounds (mass M l), ∀ i, (v.row hχ Bhat E₀ E₁ f j i).Derivatives)
    (k : ℕ) :
    let r := v.row hχ Bhat E₀ E₁ f (rounds (mass M l))
    let P := fun i => clockAt (D i)
    InitialJets P (k+1) (fun i => (r i).u) ∧ InitialJets P k (fun i => (r i).v) := by
  intro r P
  have h₀ := (LateProfile.Primitive.radius_mono (radius_pos α 30 l) (Nat.zero_le _)).trans_lt hr
  have hi := v.seed_trace s hT hΔ h₀ (k+1)
  have hc := (v.accumulated hχ Bhat E₀ E₁ f s hΔ hr h hd k).1
  have hu : JetContinuous ε (k+1) (fun i => Capped.field (r i).u (P i).left) := by
    have ha := hc.add (show JetContinuous ε (k+1) (fun i =>
      Capped.field (v.u M J i) (P i).left) from hi) w.width
    simpa only [P,sub_add_cancel] using ha
  refine ⟨hu,hu.differentiate (g := fun i => Capped.field (r i).v (P i).left) w.width ?_⟩
  intro i x y hy
  exact (hd _ le_rfl i).horizontal (by decide : 0 < 14) (P i).left x hy

end GsqgSingular.TrialChoice.Responses
