/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationPacket
public import GsqgSingular.LateGraphScale
public import GsqgSingular.LateGraphVariation
public import GsqgSingular.PreparedYoungPacket
public import GsqgSingular.CarrierPrincipalOrder
public import GsqgSingular.CarrierStripModes
public import GsqgSingular.CarrierTruncated

@[expose] public section

/-!
# Initial row from the finite harmonic expansion

The primitive, derivative and time rate are built from the same
principal path and the same finite list of homogeneous profiles.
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

def seedU : Packet α ε m b c A H M :=
  let P := A.clock α b c
  let G := grid H l
  let K := cap M l
  let U := down (show 0+m ≤ m+1 by omega) V
  PreparedYoung.Packet.primitive (P.admissible (cap_nonneg M l)) (radius α 30 l) p
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W r.small r.upper U)
    (Allowance.shellPath P G K m (s.prim_regular r))

def seedV : Packet α ε m b c A H M :=
  let P := A.clock α b c
  let G := grid H l
  let K := cap M l
  let U := down (show 0+m ≤ m+1 by omega) V
  PreparedYoung.Packet.initial (P.admissible (cap_nonneg M l)) (radius α 30 l) p
    (ell G (ENNReal.ofReal K) P.W r.small r.upper U)
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W r.small r.upper U)
    (Allowance.shellPath P G K m s.regular)
    (Allowance.shellPath P G K m (s.prim_regular r))

def seedD : Packet α ε m b c A H M :=
  let P := A.clock α b c
  let G := grid H l
  let K := cap M l
  let W := rate w A.scalePath A.shearPath (down (show 0+m ≤ m+1 by omega) V)
  predicted (P.admissible (cap_nonneg M l)) (radius α 30 l) p
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W r.small r.upper W)
    (fun j => (P.f:ℂ) • Allowance.shellPath P G K m (s.bundle_regular r) j)

def linearSource (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (T : Moving.Stretch (A.clock α b c)) : Packet α ε m b c A H M :=
  let P := A.clock α b c
  let G := grid H l
  let K := cap M l
  let X := ell G (ENNReal.ofReal K) P.W w.width w.thin (down (show 0+m ≤ m+1 by omega) V)
  predicted (P.admissible (cap_nonneg M l)) (radius α 30 l) p
    ((A.full w hm hp b c).act G K X)
    (fun j => (clock G (ENNReal.ofReal K) P.W (domain ε) m ((A.stretch α b c).ratio T)).map
      (Allowance.shellPath P G K m (s.bundle_regular r) j))

end GsqgSingular.LateIteration
