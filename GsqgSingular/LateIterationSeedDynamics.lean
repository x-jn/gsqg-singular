/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationCarrier
public import GsqgSingular.PreparedYoungSeed

@[expose] public section

/-!
# Time and space derivatives of the initial harmonic packet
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

theorem seed_dynamics (σ : Band.Scales (α-1) R ε)
    (res : Resolves α ε A.f (nextScale l^(-40:ℝ)) φ)
    (hw : Band.SmoothWave ε φ (α-1) A.f (nextScale l^(-40:ℝ)) F)
    (ht : (A.clock α b c).TimeDeriv V (rate w A.scalePath A.shearPath V))
    (hv : ∀ t, ∀ y ∈ domain ε, value 0 (V t) (-y) = -conj (value 0 (V t) y)) :
    let u := seedU A m b c H M s r V
    let v := seedV A m b c H M s r V
    let d := seedD w A m b c H M s r V
    (Parity 1 u ∧ Parity (-1) v ∧ Parity 1 d) ∧
      PreparedYoung.Packet.Spatial u v ∧ PreparedYoung.Packet.Temporal u d := by
  let P := A.clock α b c
  let h : 0+m ≤ m+1 := by omega
  let U := down h V
  let W := rate w A.scalePath A.shearPath U
  have hrate : P.TimeDeriv U W := Carrier.Principal.lower_rate w σ ht h
  have href : ∀ t, ∀ y ∈ domain ε, value 0 (U t) (-y) = -conj (value 0 (U t) y) := by
    intro t y hy
    rw [show U t = _ from Carrier.Principal.down_apply h V t,Carrier.Principal.down_value]
    exact hv t y hy
  have hh : P.h = P.f * P.L^(-40:ℝ) := by
    change A.f / nextScale l ^ 40 = A.f * nextScale l ^ (-40:ℝ)
    rw [Real.rpow_neg A.positive.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,div_eq_mul_inv]
  exact ⟨PreparedYoung.Packet.initial_parity P _ _ m s r (cap_nonneg M l) _
      U W hb res hw hrate href,
    PreparedYoung.Packet.initial_space P _ _ m s r (cap_nonneg M l) _ U hb,
    PreparedYoung.Packet.initial_time P _ _ m s r (cap_nonneg M l) _ U W hb hh hrate⟩

end GsqgSingular.LateIteration
