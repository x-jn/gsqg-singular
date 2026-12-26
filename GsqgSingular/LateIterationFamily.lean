/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationChoiceTracked
public import GsqgSingular.LateIterationSelected

@[expose] public section

/-!
# Continuous family of fully selected rows
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateGraph.Motion.Solver
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator Hyperplane WeightedStep LateIteration MeasureTheory
open StripTimes PacketBudget
open Band (density Scales)

variable {E α ε R Q C l a H M : ℝ} {φ χ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {Z : Type*} [TopologicalSpace Z] {D : Z → Motion (nextScale l) E}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : ∀ z, Family ε m (D z).s} (p : ∀ z, (D z).Solver w σ m b c C U Y (F z))
  (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
  (hχ : GraphKernel.Window χ)
  (N : ∀ x, Packet α ε m b c (D x) H M → Packet α ε m b c (D x) H M)
  (h : Motion.Parametric D a)
  (hf : ∀ x y, (D x).f = (D y).f) (hc : ∀ x y, (D x).c₀ = (D y).c₀)
  (hs : Continuous (fun x => (D x).s))
  {B : ℕ → ℝ} {t β gain : ℝ} {n : ℕ}
  (s : ∀ x, (D x).Standard w hm hp b c H M (Motion.price φ α m C) B t n)
  (r : ∀ x, InitialRow α ε m b c (D x) H M)

include h hf hc hs s

theorem rows_tracked (hinit : TrackedRows (Icc a 0) r)
    (hb : ∀ x, Controlled ((p x).scheme hm hp hχ H M (N x)) (observation w σ m) (r x) β gain)
    (hodd : ∀ x, ∀ i ≤ rounds (mass M l),
      (((p x).scheme hm hp hχ H M (N x)).run (r x) i).Reflects)
    (hNL : ∀ v : ∀ x, Packet α ε m b c (D x) H M,
      (∀ x, (((D x).clock α b c).Z (observation w σ m)).mass (v x - (r x).v) ≤
        (nextScale l)^(-β)) →
      (∀ x, Parity (-1) (v x)) → Tracked (Icc a 0) v → Tracked (Icc a 0) (fun x => N x (v x))) :
    ∀ i ≤ rounds (mass M l), TrackedRows (Icc a 0)
      (fun x => ((p x).scheme hm hp hχ H M (N x)).run (r x) i) :=
  tracked_run (Q := fun x => (D x).clock α b c)
    (fun x => (p x).scheme hm hp hχ H M (N x)) r hinit
    (fun i hi x => (s x).cells m (i+1) hi)
    (fun _ hn => pick_tracked p hm hp (cap_nonneg M l) h hf hc hs hn)
    (fun _ hn => h.cut_tracked w hm hp b c hχ (PacketBudget.radius α 20 l) hn)
    (fun _ hn => h.full_tracked w hm hp b c hn)
    (fun i hi hv => hNL _ (fun x => (hb x i hi).1) (fun x => (hodd x i hi).2.1) hv)

omit hf hc hs s in
theorem selected_initial_tracked
    {u v d : ∀ x, Packet α ε m b c (D x) H M}
    (hu : Tracked (Icc a 0) u) (hv : Tracked (Icc a 0) v) (hd : Tracked (Icc a 0) d)
    (hn : Tracked (Icc a 0) (fun x => N x (v x))) :
    TrackedRows (Icc a 0) (fun x =>
      ((p x).scheme hm hp hχ H M (N x)).initial (u x) (v x) (d x)) :=
  initial_tracked (Q := fun x => (D x).clock α b c)
    (fun x => (p x).scheme hm hp hχ H M (N x)) hu hv hd
    (h.cut_tracked w hm hp b c hχ (PacketBudget.radius α 20 l) hv) hn (h.scale_continuous α b c)

end GsqgSingular.LateGraph.Motion.Solver
