/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticResponse
public import GsqgSingular.LateAnalyticSafe
public import GsqgSingular.PreparedOldLateDefs
public import GsqgSingular.YoungStripLateTrackedTrial

@[expose] public section

/-!
# The actual cutoff and both exterior maps on the late packet
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph LateIteration
open LateGraph.Moving.Stretch

variable {α ε R C H l L : ℝ} {φ χ : ℝ → ℝ} {m : ℕ}
    (w : Propagator.StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (Propagator.signedProfile φ) R)
    (hχ : GraphKernel.Window χ) (d : ℝ)
    {Z : Type*} [TopologicalSpace Z] {P : Z → Moving}
    (hr : ∀ z, (P z).r₀ ≤ 1)
    (S : ∀ z, Moving.Stretch (P z)) (B Bhat : ∀ z, C((P z).Time,ℝ))
    {E₀ E₁ : ∀ z, Packet (P z) ε C H l m → Packet (P z) ε C H l m}

def response (E₀ E₁ : ∀ z, Packet (P z) ε C H l m → Packet (P z) ε C H l m)
    (f : ∀ z, Packet (P z) ε C H l m) (z : Z) (v : Packet (P z) ε C H l m) :=
  nonlinear w (hr z) (S z) (finiteKernel (data w hm hp) hχ d) (B z) (Bhat z)
    (E₀ z) (E₁ z) (f z) v


variable {f v : ∀ z, Packet (P z) ε C H l m}

theorem response_parity
    (h₀ : ∀ z, PreparedOld.Late.Control (P z) ε C H l m (E₀ z))
    (h₁ : YoungStrip.Late.Preserves P ε C H l m E₁)
    (z : Z) {u : Packet (P z) ε C H l m}
    (hf : Parity (-1) (f z)) (hu : Parity (-1) u)
    (hf' : Safe (S z) (f z)) (hu' : Safe (S z) (f z + u)) :
    Parity 1 (response w hm hp hχ d hr S B Bhat E₀ E₁ f z u) :=
  nonlinear_parity w (hr z) (S z) (B z) (Bhat z) (symmetric_cut w hm hp hχ d)
    hf hu hf'.small hu'.small ((h₀ z).parity hf'.2 hf)
    ((h₀ z).parity hu'.2 (hf.add hu)) (h₁.1 z _ hu'.2 (hf.add hu))

variable {I : Set ℝ} [CompactSpace I]


theorem response_tracked
    (h₀ : PreparedOld.Late.ContinuousFamily I P ε C H l m E₀)
    (h₁ : YoungStrip.Late.Preserves P ε C H l m E₁)
    (hS : ScaleTracked I S) (hL : LocallyBounded S)
    (hB : RealTracked I B) (hBhat : RealTracked I Bhat)
    (hf : Tracked I f) (hv : Tracked I v)
    (hodd : ∀ z, Parity (-1) (f z + v z))
    (hf' : ∀ z, Safe (S z) (f z)) (hv' : ∀ z, Safe (S z) (f z + v z)) :
    Tracked I (fun z => response w hm hp hχ d hr S B Bhat E₀ E₁ f z (v z)) :=
  nonlinear_tracked_local w hr (finiteKernel (data w hm hp) hχ d) hS hL hB hBhat
    hf hv (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
    (fun z => (hf' z).1) (fun z => (hv' z).1)
    (h₀.tracked hf (fun z => (hf' z).2))
    (h₀.tracked (hf.add hv) (fun z => (hv' z).2))
    (h₁.2 I _ (hf.add hv) (fun z => (hv' z).2) hodd)

end GsqgSingular.LateAnalytic
