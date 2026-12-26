/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartStatement
public import GsqgSingular.LateStartUniform
public import GsqgSingular.LateStartExterior
public import GsqgSingular.LateStartShells
public import GsqgSingular.LateStartIdentification
public import GsqgSingular.LateStartTotal

@[expose] public section

/-!
# The initial row of the iteration with the physical cutoff and exact clock
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2600000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open StripTimes PacketBudget Filter Propagator
open Carrier Carrier.Lift
open Carrier.Lift.Allowance (shellPath Masses FrozenOutput)
open LateIteration (Packet seedV linearSource potential)

variable {α ε Q E H M l R U Ω W B B' t C : ℝ} {φ χ : ℝ → ℝ} {m i p : ℕ}
    {Z : Coeff} {F : ℝ → ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem seed_source (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hχ : GraphKernel.Window χ)
    (I : LateGraph.Range) (A : Motion (nextScale l) E) (b c : ℕ)
    (hf : A.f ∈ Icc I.lo I.hi)
    (hs : ScaleBounds w hm hp I A b c i Ω U B B' W C R)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hW : 1 ≤ W) (ha : B * log 2 ≤ W)
    (hC : 0 ≤ C)
    (hb : CutBound (grid H l) (radius α 30 l) 0 m (cap M l) (A.clock α b c).base B t)
    (hb' : CutBound (grid H l) (radius α 30 l) 0 (m+1) (cap M l) (A.clock α b c).base B' t)
    (hΩ : A.f ≤ Ω) (hp' : 1 ≤ p)
    (s : Solution α ε A.f (nextScale l ^ (-40:ℝ)) φ F p Z)
    (r : Region α ε A.f φ)
    (hmass : Masses (A.clock α b c) (grid H l) (cap M l) m W s r C)
    (hout : FrozenOutput (A.clock α b c) (grid H l) (cap M l) m (cap_nonneg M l)
      (radius α 30 l) s r (omitted (ballPower α m) (nextScale l)))
    (hmoving : MovingEvaluation (A.stretch α b c)
      (Moving.Stretch.finiteKernel (Moving.Stretch.data w hm hp) hχ (radius α 20 l))
      (shellPath (A.clock α b c) (grid H l) (cap M l) m s.regular)
      (cap_nonneg M l) (radius α 30 l) p (epsilon l))
    (u : Jet (domain ε) (m+1)) (V : C(Icc A.s (0:ℝ),Jet (domain ε) (m+1)))
    (hV : Principal.InTime (A.clock α b c) i u V) (hu : ‖u‖ ≤ U)
    (hz : value 0 u = Z 1 1)
    (O : Observation (domain ε) m X)
    (Bhat : C(Icc A.s (0:ℝ),ℝ))
    (E₀ E₁ : Packet α ε m b c A H M → Packet α ε m b c A H M)
    (f : Packet α ε m b c A H M)
    (hhat : ‖A.shearPath - Bhat‖ ≤ epsilon l ^ 2)
    (hsmall : ‖YoungStrip.Late.plain (A.clock α b c).W ε M H l m f‖ ≤ epsilon l ^ 2)
    (h₀ : PreparedOld.Late.Control (A.clock α b c) ε M H l m E₀)
    (h₁ : ∀ x, ‖YoungStrip.Late.plain (A.clock α b c).W ε M H l m x‖ ≤ 1/64 →
      PreparedYoung.Controlled (A.clock α b c) α l m (1/32) O E₁ x) :
    let P := A.clock α b c
    let T := frozen P I hf
    P.Y O (source ((A.cut w hm hp b c hχ (radius α 20 l)).act (grid H l) (cap M l))
      (potential w hm hp hχ A (b := b) (c := c) Bhat E₀ E₁ f)
      (seedV A m b c H M s r V)
      (linearSource w A m b c H M s r V hm hp T)) ≤ nextScale l ^ (-2 * ballPower α m) := by
  intro P T
  let S := A.stretch α b c
  let G := grid H l
  let K := cap M l
  let D := radius α 20 l
  let Y := shellPath P G K m s.regular
  let Pr := shellPath P G K m (s.prim_regular r)
  let v := Principal.down (show 0+m ≤ m+1 by omega) V
  let ℓ := Principal.ell G (ENNReal.ofReal K) P.W w.width w.thin v
  let prim := Principal.primitive G (ENNReal.ofReal K) P.W w.width w.thin v
  have h := hs.margins
  have hl := lowered_inputs G K w.width w.thin h hW hΩ hs.caps (q_ge_one l)
    hs.weight hs.error s hV hu hz
  have hy := actual_shells s r h hC hs.shell hs.square rfl rfl hmass
  have hT : ∀ t, T.lam t = P.f := fun _ => rfl
  have he := actual_bundle (G := G) (K := K) s r w hm hp T hT
  have hterminal := terminal_evaluation w hm hp hχ D T hT s r hout
  have hslow := plain_slow S h hs.clock.scale hsmall
  have hext := exterior O h hsmall h₀ h₁
  have hy₀ := total_motion w hm hp hχ I A b c hf O (cap_nonneg M l)
    hb hB ha h hs.clock hs.fixed hs.terminal (clock_distance hs.error)
    Y Pr hy (radius_pos α 30 l) ((by norm_num : (1:ℝ) ≤ 8).trans hs.cutoff)
    hs.remote hb' hB' hs.current hs.successor hW hs.window ℓ prim f hl hp'
    (shellPath P G K m (s.potential r)) (shellPath P G K m (s.bundle_regular r))
    he hmoving hterminal Bhat hhat hslow E₀ E₁ hext
  refine le_trans hy₀ ?_
  have hpositive := Real.rpow_pos_of_pos A.positive (-2 * ballPower α m)
  unfold share
  linarith only [hpositive]

end GsqgSingular.LateStart
