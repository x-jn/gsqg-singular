/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResidual
public import GsqgSingular.LateIterationReflect
public import GsqgSingular.LateIterationContinuous
public import GsqgSingular.LateIterationDeriv
public import GsqgSingular.LateAnalyticClock

@[expose] public section

/-!
# Computing the initial residual of the prescribed primitive

The initial source is evaluated from the two spatial potentials and
the prescribed derivative. Its parity and parameter dependence follow
from the same three input paths.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open scoped ComplexConjugate

variable {P : Moving} {G : Grid} {K Δ ε : ℝ} {hK : 0 ≤ K}
  {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {X : Type*} [TopologicalSpace X] {Q : X → Moving} {I : Set ℝ} [CompactSpace I]

namespace Scheme

theorem initial_derivatives (S : Scheme P G E m hK Δ) {u v d : P.Paths G K E m}
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (ht : ∀ j, P.TimeDeriv (coeff u j) (coeff d j)) :
    (S.initial u v d).Derivatives := ⟨hx,ht⟩

theorem initial_reflects (S : Scheme P G (domain ε) m hK Δ)
    {u v d : P.Paths G K (domain ε) m}
    (hu : Parity 1 u) (hv : Parity (-1) v) (hd : Parity 1 d)
    (hc : Parity 1 (S.cut.act G K v)) (hn : Parity 1 (S.N v)) :
    (S.initial u v d).Reflects := by
  have he : Parity 1 (S.divide d) := hd.real_clock (reciprocal S.scale.lam S.scale.pos)
    (fun t => by
      change conj ((S.scale.lam t:ℂ)⁻¹) = (S.scale.lam t:ℂ)⁻¹
      rw [map_inv₀,Complex.conj_ofReal])
  exact ⟨hu,hv,hd,(hc.add hn).sub he⟩

end Scheme

theorem initial_tracked (S : ∀ x, Scheme (Q x) G E m hK Δ)
    {u v d : ∀ x, (Q x).Paths G K E m}
    (hu : Tracked I u) (hv : Tracked I v) (hd : Tracked I d)
    (hc : Tracked I (fun x => (S x).cut.act G K (v x)))
    (hn : Tracked I (fun x => (S x).N (v x)))
    (hl : Continuous fun x => (S x).scale.lam.comp (clamp I (Q x))) :
    TrackedRows I (fun x => (S x).initial (u x) (v x) (d x)) := by
  have hr : Continuous fun x =>
      (reciprocal (S x).scale.lam (S x).scale.pos).comp (clamp I (Q x)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (Complex.continuous_ofReal.comp
      ((hl.comp continuous_fst).eval continuous_snd)).inv₀
        (fun p => Complex.ofReal_ne_zero.mpr ((S p.1).scale.pos _).ne')
  exact ⟨hu,hv,hd,(hc.add hn).sub (LateAnalytic.tracked_clock hd hr)⟩

end GsqgSingular.LateIteration
