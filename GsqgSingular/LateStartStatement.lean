/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartFrozen
public import GsqgSingular.LateIterationCarrier
public import GsqgSingular.LateIterationResponse
public import GsqgSingular.CarrierWave
public import GsqgSingular.PreparedYoungControl
public import GsqgSingular.PreparedOldLateDefs

@[expose] public section

/-!
# Uniform starting estimate on the prescribed frequency grid
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator StripTimes PacketBudget Filter
open Carrier Carrier.Lift
open LateIteration (Packet seedV linearSource potential)

universe v
variable {α ε Q E H M c₀ R U : ℝ} {φ χ : ℝ → ℝ} {m : ℕ}

/-- The radius and all input costs are fixed before the moving clock
and the family of exterior fields. The chosen carrier, primitive and
rate live on the very same capped lattice. -/
def InitialEstimate (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hχ : GraphKernel.Window χ) (I : LateGraph.Range) (E H M c₀ R U : ℝ)
    (b c i : ℕ) (D : coefficientData) (l : ℝ) : Prop :=
  ∀ (A : Motion (nextScale l) E) (hf : A.f ∈ Icc I.lo I.hi), c₀ ≤ A.c₀ →
    ∀ {ρ B d : ℝ} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {F : ℝ → ℂ} {Z : Coeff},
    WaveAt α ε R ρ B (nextScale l) R d φ w.bump
      (PacketBudget.degree (ballPower α m)) D C₂ C₁ CQ A.f F Z →
    ∀ (s : Solution α ε A.f (nextScale l ^ (-40:ℝ)) φ F
          (PacketBudget.degree (ballPower α m)) Z)
      (r : Region α ε A.f φ)
      (u : Jet (domain ε) (m+1)) (V : C(Icc A.s (0:ℝ),Jet (domain ε) (m+1))),
    Principal.InTime (A.clock α b c) i u V → ‖u‖ ≤ U → value 0 u = Z 1 1 →
    ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (O : Observation (domain ε) m X)
      (Bhat : C(Icc A.s (0:ℝ),ℝ))
      (E₀ E₁ : Packet α ε m b c A H M → Packet α ε m b c A H M)
      (f : Packet α ε m b c A H M),
      let P := A.clock α b c
      let T := frozen P I hf
      ‖A.shearPath - Bhat‖ ≤ epsilon l ^ 2 →
      ‖YoungStrip.Late.plain P.W ε M H l m f‖ ≤ epsilon l ^ 2 →
      PreparedOld.Late.Control P ε M H l m E₀ →
      (∀ x, ‖YoungStrip.Late.plain P.W ε M H l m x‖ ≤ 1/64 →
        PreparedYoung.Controlled P α l m (1/32) O E₁ x) →
      P.Y O (source ((A.cut w hm hp b c hχ (radius α 20 l)).act (grid H l) (cap M l))
        (potential w hm hp hχ A (b := b) (c := c) Bhat E₀ E₁ f)
        (seedV A m b c H M s r V)
        (linearSource w A m b c H M s r V hm hp T)) ≤ nextScale l ^ (-2 * ballPower α m)

end GsqgSingular.LateStart
