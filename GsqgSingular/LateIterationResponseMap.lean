/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationSafety
public import GsqgSingular.LateIterationResponse
public import GsqgSingular.LateAnalyticMotion

@[expose] public section

/-!
# Admissible nonlinear arguments through the whole iteration

The exterior tail is known to be continuous only on the real odd
subspace. We first preserve reflection at every step. Only then do we
apply its continuity theorem to the sequence of right hand sides.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph


open Propagator PacketBudget StripTimes
open LateGraph.Moving.Stretch (finiteKernel data)

variable {E α ε H M Q a l : ℝ} {φ χ : ℝ → ℝ} {m b c : ℕ}
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
  (hχ : GraphKernel.Window χ)

variable {Z : Type*} [TopologicalSpace Z] {D : Z → Motion (nextScale l) E}
  {Bhat : ∀ x, C(((D x).clock α b c).Time,ℝ)}
  {E₀ E₁ : ∀ x, Packet α ε m b c (D x) H M → Packet α ε m b c (D x) H M}
  (h₁ : YoungStrip.Late.Preserves (fun x => (D x).clock α b c) ε M H l m E₁)
  {f : ∀ x, Packet α ε m b c (D x) H M}
  (hf : ∀ x, Parity (-1) (f x))
  (hsmall : ∀ x, PlainSmall ((D x).stretch α b c) (f x) (1/128))

include h₁ hf hsmall

theorem potential_parity
    (h₀ : ∀ x, PreparedOld.Late.Control ((D x).clock α b c) ε M H l m (E₀ x))
    (x : Z) {u : Packet α ε m b c (D x) H M}
    (hu : Parity (-1) u)
    (hs : PlainSmall ((D x).stretch α b c) (f x + u) (1/32)) :
    Parity 1 (potential w hm hp hχ (D x) (Bhat x) (E₀ x) (E₁ x) (f x) u) :=
  LateAnalytic.response_parity w hm hp hχ (radius α 20 l)
    (fun z => LateAnalytic.motion_bound (D z) α b c) (fun z => (D z).stretch α b c)
    (fun z => (D z).shearPath) Bhat h₀ h₁ x (hf x) hu
    ((hsmall x).mono (by norm_num : (1:ℝ)/128 ≤ 1/32)) hs

theorem potential_tracked (h : Motion.Parametric D a)
    (h₀ : PreparedOld.Late.ContinuousFamily (Icc a 0) (fun x => (D x).clock α b c) ε M H l m E₀)
    (hb : LateAnalytic.RealTracked (P' := fun x => (D x).clock α b c) (Icc a 0) Bhat)
    (hc : Tracked (Icc a 0) f)
    {v : ∀ x, Packet α ε m b c (D x) H M}
    (hv : Tracked (Icc a 0) v) (ho : ∀ x, Parity (-1) (v x))
    (hs : ∀ x, PlainSmall ((D x).stretch α b c) (f x + v x) (1/32)) :
    Tracked (Icc a 0) (fun x => potential w hm hp hχ (D x)
      (Bhat x) (E₀ x) (E₁ x) (f x) (v x)) :=
  LateAnalytic.motion_tracked w hm hp hχ (radius α 20 l) b c h h₀ h₁ hb hc hv
    (fun x => (hf x).add (ho x)) (fun x =>
      (hsmall x).mono (by norm_num : (1:ℝ)/128 ≤ 1/32)) hs

end GsqgSingular.LateIteration
