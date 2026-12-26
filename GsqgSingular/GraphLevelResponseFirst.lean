/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseSelection

@[expose] public section

/-!
# The first strip in the time convention of the clock equations

The trajectory is constructed on [0,S] and the graph equation is needed
on [−S,0]. The graph is evaluated at t = s + S. The exterior field is
evaluated at this same physical time.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Real
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.Weights
open Horizontal.KernelData (Strip Hermitian)

namespace Time

variable {S ε : ℝ} {Z : Event → ℝ}

def event (S : ℝ) (q : Event) : Event := ((q.1.1+S,q.1.2),q.2)

def shifted (S : ℝ) (Z : Event → ℝ) : Event → ℝ := Z ∘ event S

theorem shift_mem {s : ℝ} (hs : s ∈ Icc (-S) 0) : s+S ∈ J S :=
  ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem event_maps (S ε : ℝ) :
    MapsTo (event S) (shape (Icc (-S) 0) (bands ε)) (shape (J S) (bands ε)) :=
  fun _ h => ⟨⟨shift_mem h.1.1,trivial⟩,h.2⟩

theorem shifted_regular {r : ℕ∞ω} (hZ : ContDiffOn ℝ r Z (shape (J S) (bands ε))) :
    ContDiffOn ℝ r (shifted S Z) (shape (Icc (-S) 0) (bands ε)) :=
  hZ.comp (((contDiffOn_fst.fst.add contDiffOn_const).prodMk contDiffOn_fst.snd).prodMk
    contDiffOn_snd) (event_maps S ε)

theorem shifted_small (hS : 0 < S) (hε : 0 < ε)
    (hZ : ContDiffOn ℝ 1 Z (shape (J S) (bands ε)))
    (hz : ∀ q ∈ shape (J S) (bands ε), |Z q| +
      ‖fderivWithin ℝ Z (shape (J S) (bands ε)) q ((0,0),1)‖ ≤ 1/16) :
    ∀ q ∈ shape (Icc (-S) 0) (bands ε), |shifted S Z q| +
      ‖fderivWithin ℝ (shifted S Z) (shape (Icc (-S) 0) (bands ε)) q ((0,0),1)‖ ≤ 1/16 := by
  intro q hq
  have hm := event_maps S ε
  have d := hasFDerivWithinAt_id (𝕜 := ℝ) (s := shape (Icc (-S) 0) (bands ε)) q
  have hd := (hZ.differentiableOn one_ne_zero _ (hm hq)).hasFDerivWithinAt.comp q
    (((d.fst.fst.add_const S).prodMk d.fst.snd).prodMk d.snd) hm
  unfold shifted
  rw [hd.fderivWithin (unique_shape (uniqueDiffOn_Icc (neg_lt_zero.mpr hS))
    (unique_bands hε) _ hq)]
  exact hz _ (hm hq)

theorem shifted_equation {p : ℝ → ℝ} {l s ν β : ℝ} {K : ℝ → ℝ → ℝ} {Ψ : Field}
    (he : GraphEquation (J S) ε K p (fun _ => l) Z (s+S) ν β Ψ) :
    GraphEquation (Icc (-S) 0) ε K p (fun _ => l) (shifted S Z) s ν β Ψ := by
  intro x y hy
  have hd : HasDerivWithinAt (fun t => t+S) 1 (Icc (-S) 0) s :=
    ((hasDerivAt_id' s).add_const S).hasDerivWithinAt
  have d := (he x y hy).comp s hd (fun _ hr => shift_mem hr)
  rw [mul_one] at d
  exact d

end Time

namespace Family.TorusResponse
open Time (column J Follows Trace scaledX shifted)

variable {S ε l : ℝ} {m n N : ℕ} {hN : 0 < N}
    {V : Weights (J S)} {D : Family ε m} {φ : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1100000

/-- A first-grid carrier and correction give an admissible strip graph
with the required period, vertical size bounds, and exact time equation. -/
theorem first_graph (R : D.TorusResponse V (Mixed.first N hN)) {Ψ : Path}
    (hS : 0 < S) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hV : ∀ t, V.w t ≤ 1) (hω : ∀ t, V.ω t = l)
    (hgrid : l*D.L = 2*π*N)
    {hn : n+1 ≤ m} {w z g e : Strip V (Mixed.first N hN) ε m}
    (hu : ‖w+z‖ ≤ 1/32) (hr : Hermitian (w+z))
    (he : Trace hS.le (w+z) g Ψ)
    (hw : Follows hS.le w (scaledX hn (R.plane.apply w - e)))
    (hz : Follows hS.le z (scaledX hn (R.plane.L z + R.source w z g e))) :
    let Z := shifted S (column hS.le (w+z) 0)
    let I := Icc (-S) 0
    Admissible ε I (signedDensity φ) Z ∧
      (∀ q ∈ shape I (bands ε), |Z q| +
        ‖fderivWithin ℝ Z (shape I (bands ε)) q ((0,0),1)‖ ≤ 1/16) ∧
      (∀ s ∈ I, ∀ y ∈ bands ε, Function.Periodic (fun x => Z ((s,x),y)) (2*π*N)) ∧
      (∀ s ∈ I, ∃ M, 0 ≤ M ∧ HorizontalBound I ε Z s M) ∧
      (∀ s ∈ I, GraphEquation I ε (onPeriod D.L (periodicKernel D.α D.δ))
        (signedDensity φ) (fun _ => l) Z s 1 0 (Ψ (s+S))) := by
  intro Z I
  obtain ⟨A,hrep,heq⟩ := R.graph_of_correction hS hφ hq hc hχ hV
    (lam := fun _ => l) (fun t => (hω t).symm) hu hr he hw hz
  have hsmall := Time.shifted_small hS D.small A.smooth
    (graph_small D.small D.upper D.order A.smooth hV hu hrep)
  have B := admissible_of_bump hφ D.small D.upper (Time.shifted_regular A.smooth) hsmall
  have hp : ∀ s ∈ I, ∀ y ∈ bands ε, Function.Periodic (fun x => Z ((s,x),y)) (2*π*N) := by
    intro s hs y hy
    rw [← hgrid]
    exact periodic_of_first hN hgrid (hrep ⟨s+S,Time.shift_mem hs⟩) y hy
  refine ⟨B,hsmall,hp,?_,fun s hs => Time.shifted_equation (heq _ (Time.shift_mem hs))⟩
  intro s hs
  have hP : 0 < 2*π*N := by positivity
  exact B.periodic_horizontal_bound (uniqueDiffOn_Icc (neg_lt_zero.mpr hS)) hs hP.ne' (hp s hs)

end Family.TorusResponse
end GsqgSingular.GraphLevel.ErrorMode
