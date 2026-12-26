/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungOld
public import GsqgSingular.PreparedYoungTrialMatch
public import GsqgSingular.PreparedYoungFrames
public import GsqgSingular.LateAnalyticStage
public import GsqgSingular.SmoothTopology

@[expose] public section

/-! # Physical exterior fields and the original slow graph in a common moving frame -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Scales FrameChain
open EarlyEnergy (Parameters youngPath)
open MovingProfile (RowFamily Timed)
open PreparedYoung (spanBox)
open PreparedYoung.Window (clock inverse original)
open TrialUpdate (Domain box packetRate)
open PacketBudget (cap radius)
open LateGraph (grid)
open Horizontal.VerticalJet (domain)
open scoped ENNReal GsqgSingular.LateGraph.Moving

set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

variable {a : Parameters} {b c C₀ τ ε R : ℝ} {m i j : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    {Φ : SlowGraph.Profile a.α ε 15}

/-- A single triple of maps on the same family of time intervals.
The inverse in the physical representations is fixed by the input row. -/
structure Components (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)
    (bg : SlowGraph.Prepared Φ a.C a.H C₀ a.lo a.hi R j (L b i)) (p r : ℕ) where
  f : ∀ x, (clock hb hy hf h hr p r x).Paths (grid a.H (L b i))
    (cap a.C (L b i)) (domain ε) 14
  E₀ : ∀ x, PreparedOld.Late.Graph (clock hb hy hf h hr p r x) ε a.C a.H (L b i) 14 →
    PreparedOld.Late.Graph (clock hb hy hf h hr p r x) ε a.C a.H (L b i) 14
  E₁ : ∀ x, PreparedOld.Late.Graph (clock hb hy hf h hr p r x) ε a.C a.H (L b i) 14 →
    PreparedOld.Late.Graph (clock hb hy hf h hr p r x) ε a.C a.H (L b i) 14
  tracked : LateIteration.Tracked (spanBox (L b i)) (Q := clock hb hy hf h hr p r) f
  attached : ∀ x, PreparedYoung.Slow.Attached (L b i)
    ((hb.motion hy hf h hr x).stretch a.α p r) (inverse hb hy hf h hr p r x)
    (original (m := 14) bg F P x) (f x)
  old : PreparedOld.Late.Prepared (clock hb hy hf h hr p r) ε a.C a.H (L b i) 14
    (fun x t => P (x,inverse hb hy hf h hr p r x t))
    (fun x t => ((hb.motion hy hf h hr x).stretch a.α p r).lam t)
    (fun x t => ((Y x).speed a.α i (inverse hb hy hf h hr p r x t))⁻¹) E₀
  preserves : YoungStrip.Late.Preserves (clock hb hy hf h hr p r) ε a.C a.H (L b i) 14 E₁
  young : ∀ x, PreparedYoung.Window.Young.{0} (clock hb hy hf h hr p r x)
    a.α ε a.C a.H (L b i) (1/32) 14
    (fun t => PreparedYoung.potential a.α (radius a.α 20 (L b i))
      (θ x (inverse hb hy hf h hr p r x t)))
    (fun t => ((hb.motion hy hf h hr x).stretch a.α p r).lam t)
    (fun t => (Y x).speed a.α i (inverse hb hy hf h hr p r x t)) (E₁ x)

  source :
    ∃ (σ' : X → spanBox (L b i) → Icc 0 (T b))
      (g : ∀ x, X → PreparedOld.Late.Graph (clock hb hy hf h hr p r x) ε a.C a.H (L b i) 14 →
        PreparedOld.Late.Graph (clock hb hy hf h hr p r x) ε a.C a.H (L b i) 14),
      (∀ x s, (σ' x s:ℝ) = ClockContinuity.oldTime a.α
        (StripTimes.q (L b i)*H b i) (fun z => (Y z).F) F.S x s) ∧
      (∀ x, E₁ x = g x x) ∧
      ∀ x, YoungStrip.Late.MovingEstimates (clock hb hy hf h hr p r x) ε a.α a.C a.H
        (L b i) (Real.exp (-(7*packetRate a.α c*StripTimes.nextScale (L b i)))) 14 θ
        (hb.rowIndex hy hf h hr p r x σ') (hb.rowRate hy hf h hr p r x)
        (hb.rowLapse hy hf h hr p r x) (g x)

theorem components (a : Parameters) (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hC : 1 ≤ C₀)
    (hr : a.c ≤ 1) (hr' : a.c = packetRate a.α c) (p r : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B : ℝ} {K : ℕ → ℝ} {n i : ℕ}
      {Y : Domain a.α b first c a.H K → Stage b},
      0 < first → FrameChain.Family Y →
      ∀ (hy : ∀ x, (Y x).admissible c a.H τ i)
        {P : C(Domain a.α b first c a.H K × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
        {F : RowFamily a b i (Domain a.α b first c a.H K)}
        (hf : F.f ∈ Icc a.lo a.hi)
        (h : Timed a C₀ c τ b 8 i Y (youngPath a B n i Y) P F)
        (hb : admissibleTimes a c τ b)
        {Φ : SlowGraph.Profile a.α ε 15} {R : ℝ} {j : ℕ}
        (bg : SlowGraph.Prepared Φ a.C a.H C₀ a.lo a.hi R j (L b i)),
        PreparedYoung.Slow.reserve a.hi 14 ≤ R → 15 ≤ j →
          Nonempty (Components hb hy hf h hr bg p r) := by
  filter_upwards [PreparedYoung.Window.old_ready a hc hC ht ht' p r 14,
    PreparedYoung.Window.young.{0} a hc ht ht' he he'
      (by norm_num : (0:ℝ) < 1/32) hr hr' p r 14]
    with b hold hyoung
  intro first B K n i Y hfirst hY hy P F hf h hb Φ R j bg hR hj
  let _ : TopologicalSpace.PseudoMetrizableSpace SmoothStability.Smooth :=
    SmoothStability.observe_embedding.toIsInducing.pseudoMetrizableSpace
  obtain ⟨f,htf,hf'⟩ := PreparedYoung.Window.install hb hy hf h hr p r
    (spanBox (L b i)) bg (cap a.C (L b i)) hR hj
  obtain ⟨E₀,hE⟩ := PreparedYoung.Window.old hb hy hf h hr p r he he' hold
  obtain ⟨σ',g,hσ',hg,hg'⟩ := hyoung first hfirst (box b first K) B n i Y hY hy hf h hb
  exact ⟨⟨f,E₀,fun x => g x x,htf,hf',hE,hg,fun x => (hg' x).2,
    σ',g,hσ',fun _ => rfl,fun x => (hg' x).1⟩⟩

end GsqgSingular.TrialChoice
