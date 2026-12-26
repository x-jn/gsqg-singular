/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResponseMap
public import GsqgSingular.LateIterationFamily

@[expose] public section

/-!
# The actual potential and selected nonlinear rows

The parameter space need not be metrizable. The inverse selection
and schedule of cutoffs stay fixed across the inputs while the left
endpoint can vary.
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
  {Bhat : ∀ x, C(((D x).clock α b c).Time,ℝ)}
  {E₀ E₁ : ∀ x, Packet α ε m b c (D x) H M → Packet α ε m b c (D x) H M}
  (h : Motion.Parametric D a)
  (hf : ∀ x y, (D x).f = (D y).f) (hc : ∀ x y, (D x).c₀ = (D y).c₀)
  (hs : Continuous (fun x => (D x).s))
  {B : ℕ → ℝ} {t gain : ℝ} {n : ℕ}
  (s : ∀ x, (D x).Standard w hm hp b c H M (Motion.price φ α m C) B t n)
  (hj : ∀ x, JetBudget ((D x).stretch α b c) m ((nextScale l)^ballPower α m / 128))
  {f u v d : ∀ x, Packet α ε m b c (D x) H M}

include h hf hc hs s hj

set_option maxHeartbeats 1800000 in
theorem dynamics
    (h₀ : ∀ x, PreparedOld.Late.Control ((D x).clock α b c) ε M H l m (E₀ x))
    (h₀' : PreparedOld.Late.ContinuousFamily (Icc a 0) (fun x => (D x).clock α b c) ε M H l m E₀)
    (h₁ : YoungStrip.Late.Preserves (fun x => (D x).clock α b c) ε M H l m E₁)
    (hB : LateAnalytic.RealTracked (P' := fun x => (D x).clock α b c) (Icc a 0) Bhat)
    (hf₁ : ∀ x, PlainSmall ((D x).stretch α b c) (f x) (1/128))
    (hv₁ : ∀ x, PlainSmall ((D x).stretch α b c) (v x) (1/128))
    (hf₂ : ∀ x, Parity (-1) (f x))
    (hpar : ∀ x, Parity 1 (u x) ∧ Parity (-1) (v x) ∧ Parity 1 (d x))
    (hspace : ∀ x j, LateGraph.symbol ((grid H l).freq j) • coeff (u x) j = coeff (v x) j)
    (htime : ∀ x j, ((D x).clock α b c).TimeDeriv (coeff (u x) j) (coeff (d x) j))
    (hft : Tracked (Icc a 0) f) (hut : Tracked (Icc a 0) u) (hvt : Tracked (Icc a 0) v)
    (hdt : Tracked (Icc a 0) d) :
    let N := fun x => LateIteration.potential w hm hp hχ (D x) (Bhat x) (E₀ x) (E₁ x) (f x)
    let S := fun x => (p x).scheme hm hp hχ H M (N x)
    let r := fun x => (S x).initial (u x) (v x) (d x)
    (∀ x, Controlled (S x) (observation w σ m) (r x) (ballPower α m) gain) →
    ∀ i ≤ rounds (mass M l),
      TrackedRows (Icc a 0) (fun x => (S x).run (r x) i) ∧
      ∀ x, ((S x).run (r x) i).Reflects ∧ ((S x).run (r x) i).Derivatives ∧
        LateAnalytic.Safe ((D x).stretch α b c) (f x + ((S x).run (r x) i).v) := by
  intro N S r hball
  have hsize (x : Z) (g : Packet α ε m b c (D x) H M)
      (hg : (((D x).clock α b c).Z (observation w σ m)).mass (g - v x) ≤
        (nextScale l)^(-ballPower α m)) :
      PlainSmall ((D x).stretch α b c) (f x + g) (1/32) :=
    (hj x).background (hf₁ x) (hv₁ x) hg
  have hbase (x : Z) : PlainSmall ((D x).stretch α b c) (f x + v x) (1/32) :=
    ((hf₁ x).add (hv₁ x)).mono (by norm_num)
  have hreflect (x : Z) : (r x).Reflects :=
    (S x).initial_reflects (hpar x).1 (hpar x).2.1 (hpar x).2.2
      ((D x).cut_parity w hm hp b c hχ (PacketBudget.radius α 20 l) (hpar x).2.1)
      (potential_parity w hm hp hχ (Bhat := Bhat) h₁ hf₂ hf₁ h₀ x (hpar x).2.1 (hbase x))
  have hall (x : Z) : ∀ i ≤ rounds (mass M l), ((S x).run (r x) i).Reflects :=
    (p x).selected_reflects hm hp hχ (N x) (s x) (r x) (hreflect x) (hball x)
      (fun g hg hs' => potential_parity w hm hp hχ (Bhat := Bhat)
        h₁ hf₂ hf₁ h₀ x hs' (hsize x g hg))
  have hstart : TrackedRows (Icc a 0) r :=
    selected_initial_tracked p hm hp hχ N h hut hvt hdt
      (potential_tracked w hm hp hχ h₁ hf₂ hf₁ h h₀' hB hft hvt
        (fun x => (hpar x).2.1) hbase)
  have htrack := rows_tracked p hm hp hχ N h hf hc hs s r hstart hball hall
    (fun g hg ho ht => potential_tracked w hm hp hχ h₁ hf₂ hf₁ h h₀' hB hft ht ho
      (fun x => hsize x (g x) (hg x)))
  intro i hi
  refine ⟨htrack i hi,fun x => ⟨hall x i hi,?_,hsize x _ (hball x i hi).1⟩⟩
  exact (p x).selected_derivatives hm hp hχ (N x) (s x) (r x)
    ⟨hspace x,htime x⟩ i hi

end GsqgSingular.LateGraph.Motion.Solver
