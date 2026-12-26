/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResidual
public import GsqgSingular.PreparedYoungPacket
public import GsqgSingular.CarrierPrincipalDynamics
public import GsqgSingular.LateGraphVariation

@[expose] public section

/-!
# Dividing the prescribed rate by the physical stretch

On the leading wave division gives the uncut linear operator. On each
higher harmonic it leaves the ratio of the frozen and actual stretches.
The proof commutes the time multiplier through every power of the
cutoff, including the last harmonic selected for the expansion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph


open Propagator
open PreparedYoung.Packet (layer series predicted win layer_succ)
open Carrier.Principal (rate ell primitive primitive_velocity)

variable {P : Moving} {G : Grid} {K Δ B c ε α Q : ℝ} {hK : 0 ≤ K}
  {E : Set ℝ} [CompactSpace E] {m p : ℕ} {φ : ℝ → ℝ}

namespace Scheme

variable (S : Scheme P G E m hK Δ)
  (hb : CutBound G Δ 0 m K P.base B c)

include hb

theorem divide_window (u : P.Paths G K E m) :
    S.divide (win (P.admissible hK) Δ u) = win (P.admissible hK) Δ (S.divide u) :=
  clock_window hK hb u _

theorem divide_layer (u : P.Paths G K E m) (j : ℕ) :
    S.divide (layer (P.admissible hK) Δ j u) =
      layer (P.admissible hK) Δ j (S.divide u) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer_succ,layer_succ,S.divide_window hb,ih]

theorem divide_predicted (u : P.Paths G K E m) (Z : ℕ → P.Paths G K E m) :
    S.divide (predicted (P.admissible hK) Δ p u Z) =
      predicted (P.admissible hK) Δ p (S.divide u) (fun j => S.divide (Z j)) := by
  simp only [predicted,series,map_add,S.divide_window hb,map_sum,S.divide_layer hb]

omit hb in
theorem divide_frozen (T : Moving.Stretch P) (hT : ∀ t, T.lam t = P.f)
    (u : P.Paths G K E m) :
    S.divide ((P.f:ℂ) • u) =
      (clock G (ENNReal.ofReal K) P.W E m (S.scale.ratio T)).map u := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [divide,clock_coeff,clock_coeff,coeff_smul,smul_apply]
  change (S.scale.lam t:ℂ)⁻¹ • ((P.f:ℂ) • coeff u j t) =
    ((T.lam t / S.scale.lam t : ℝ):ℂ) • coeff u j t
  rw [hT,Complex.ofReal_div,div_eq_inv_mul,mul_smul]

end Scheme

namespace Scheme
variable (S : Scheme P G (domain ε) m hK Δ)
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
  (b : C(P.Time,ℝ)) (U : C(P.Time,Jet (domain ε) m))

theorem divide_leading :
    S.divide (primitive G (ENNReal.ofReal K) P.W w.width w.thin (rate w S.scale.lam b U)) =
      (S.scale.full w hm hp b).act G K (ell G (ENNReal.ofReal K) P.W w.width w.thin U) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [divide,clock_coeff]
  exact primitive_velocity w.width w.thin G K S.scale w hm hp b U j t

theorem divide_start (hb : CutBound G Δ 0 m K P.base B c)
    (T : Moving.Stretch P) (hT : ∀ t, T.lam t = P.f)
    (Z : ℕ → P.Paths G K (domain ε) m) :
    S.divide (predicted (P.admissible hK) Δ p
      (primitive G (ENNReal.ofReal K) P.W w.width w.thin (rate w S.scale.lam b U))
      (fun j => (P.f:ℂ) • Z j)) =
    predicted (P.admissible hK) Δ p
      ((S.scale.full w hm hp b).act G K (ell G (ENNReal.ofReal K) P.W w.width w.thin U))
      (fun j => (clock G (ENNReal.ofReal K) P.W (domain ε) m (S.scale.ratio T)).map (Z j)) := by
  rw [S.divide_predicted hb,S.divide_leading w hm hp]
  simp_rw [S.divide_frozen T hT]

end Scheme
end GsqgSingular.LateIteration
