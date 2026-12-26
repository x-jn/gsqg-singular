/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationCarrier
public import GsqgSingular.LateIterationDivided
public import GsqgSingular.LateStartDefs

@[expose] public section

/-!
# The source of the initial row

Division by the moving stretch is applied after localization.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator StripTimes PacketBudget
open Carrier Carrier.Lift
open Carrier.Principal (down rate ell)
open PreparedYoung.Packet (predicted)
open scoped ComplexConjugate

variable {α ε R E l Q B t : ℝ} {φ : ℝ → ℝ} {F : ℝ → ℂ} {Z : Coeff}
  {p : ℕ} (w : StripProfile α ε φ)
  (A : Motion (nextScale l) E) (m b c : ℕ) (H M : ℝ)
  (s : Solution α ε A.f (nextScale l^(-40:ℝ)) φ F p Z)
  (r : Region α ε A.f φ)
  (V : C(Icc A.s (0:ℝ),Jet (domain ε) (m+1)))

variable (hb : CutBound (grid H l) (radius α 30 l) 0 m (cap M l) (A.clock α b c).base B t)

include hb

theorem seed_divide
    (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (S : Scheme (A.clock α b c) (grid H l) (domain ε) m (cap_nonneg M l) (radius α 30 l))
    (hs : S.scale = A.stretch α b c)
    (T : Moving.Stretch (A.clock α b c)) (hT : ∀ t, T.lam t = A.f) :
    S.divide (seedD w A m b c H M s r V) = linearSource w A m b c H M s r V hm hp T := by
  have he := S.divide_start (p := p) w hm hp A.shearPath (down (show 0+m ≤ m+1 by omega) V)
    hb T hT (Allowance.shellPath (A.clock α b c) (grid H l) (cap M l) m (s.bundle_regular r))
  rw [hs] at he
  exact he

theorem seed_source
    (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (S : Scheme (A.clock α b c) (grid H l) (domain ε) m (cap_nonneg M l) (radius α 30 l))
    (hs : S.scale = A.stretch α b c)
    (T : Moving.Stretch (A.clock α b c)) (hT : ∀ t, T.lam t = A.f) :
    (S.initial (seedU A m b c H M s r V) (seedV A m b c H M s r V) (seedD w A m b c H M s r V)).f =
      LateStart.source (S.cut.act (grid H l) (cap M l)) S.N (seedV A m b c H M s r V)
        (linearSource w A m b c H M s r V hm hp T) := by
  rw [← seed_divide w A m b c H M s r V hb hm hp S hs T hT]
  rfl

end GsqgSingular.LateIteration
