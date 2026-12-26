/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphClock
public import GsqgSingular.PropagatorGenerator
public import GsqgSingular.Horizontal.LatticeTime
public import GsqgSingular.YoungStripProduct

@[expose] public section

/-!
# Quadratic shear on the moving lattice

The product retains all input and output frequencies. The factor
minus B̂ is a scalar on each time slice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator 

variable {P : Moving} {G : Grid} {K α ε : ℝ} {m : ℕ}
  {φ : ℝ → ℝ} {E : Set ℝ} [CompactSpace E]

theorem allowance_one (hr : P.r₀ ≤ 1) (t : P.Time) : P.W.w t ≤ 1 :=
  (Propagator.amplitude_le P.rpos.le P.growth
    (max_le t.property.2 (neg_nonpos.mpr P.Spos.le))).trans hr

def negative (B : C(P.Time,ℝ)) : C(P.Time,ℂ) :=
  ⟨fun t => -(B t:ℂ),(Complex.continuous_ofReal.comp B.continuous).neg⟩

def pair (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (u v : P.Paths G K (domain ε) m) : P.Paths G K (domain ε) m :=
  YoungStrip.multiply 1 (domain_geometry w.width w.thin).1 (domain_geometry w.width w.thin).2
    (allowance_one hr) u (fun _ => v)

def bilinear (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    (u v : P.Paths G K (domain ε) m) : P.Paths G K (domain ε) m :=
  (clock G (ENNReal.ofReal K) P.W (domain ε) m (negative B)).map (pair w hr u v)

theorem eval_clock (σ : C(P.Time,ℂ)) (u : P.Paths G K E m) (x : ℝ) (t : P.Time) (y : E) :
    YoungStrip.eval G (ENNReal.ofReal K) P.W m x t y
      ((clock G (ENNReal.ofReal K) P.W E m σ).map u) =
      σ t * YoungStrip.eval G (ENNReal.ofReal K) P.W m x t y u := by
  have hs : synth G (ENNReal.ofReal K) P.W E m x t
      ((clock G (ENNReal.ofReal K) P.W E m σ).map u) =
      σ t • synth G (ENNReal.ofReal K) P.W E m x t u := by
    rw [← (synth_hasSum ((clock G (ENNReal.ofReal K) P.W E m σ).map u) x t).tsum_eq,
      ← (synth_hasSum u x t).tsum_eq,← (synth_hasSum u x t).summable.tsum_const_smul]
    refine tsum_congr fun j => ?_
    rw [Capped.wave,Capped.wave,clock_coeff,smul_comm _ (σ t)]
  rw [YoungStrip.eval,ContinuousLinearMap.comp_apply,hs,map_smul,smul_eq_mul]
  rfl

theorem bilinear_eval (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    (u v : P.Paths G K (domain ε) m) (x : ℝ) (t : P.Time) (y : domain ε) :
    YoungStrip.eval G (ENNReal.ofReal K) P.W m x t y (bilinear w hr B u v) =
      -(B t:ℂ) * (YoungStrip.eval G (ENNReal.ofReal K) P.W m x t y u *
        YoungStrip.eval G (ENNReal.ofReal K) P.W m x t y v) := by
  rw [bilinear,eval_clock,pair,YoungStrip.eval_multiply,pow_one]
  rfl

theorem pair_sub_left (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (u v z : P.Paths G K (domain ε) m) :
    pair w hr (u-v) z = pair w hr u z - pair w hr v z := by
  rw [pair,pair,pair,map_sub]
  rfl

theorem pair_sub_right (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (u v z : P.Paths G K (domain ε) m) :
    pair w hr z (u-v) = pair w hr z u - pair w hr z v := by
  let M := YoungStrip.multiply 1 (domain_geometry w.width w.thin).1
    (domain_geometry w.width w.thin).2 (allowance_one hr) z
  change M (fun _ => u-v) = M (fun _ => u) - M (fun _ => v)
  have e (a : P.Paths G K (domain ε) m) :
      Function.update (0 : Fin 1 → P.Paths G K (domain ε) m) 0 a = fun _ => a := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  simp only [← e (u-v),← e u,← e v]
  exact M.map_update_sub _ _ _ _

theorem bilinear_sub_left (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    (u v z : P.Paths G K (domain ε) m) :
    bilinear w hr B (u-v) z = bilinear w hr B u z - bilinear w hr B v z := by
  rw [bilinear,bilinear,bilinear,pair_sub_left,map_sub]

theorem bilinear_sub_right (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    (u v z : P.Paths G K (domain ε) m) :
    bilinear w hr B z (u-v) = bilinear w hr B z u - bilinear w hr B z v := by
  rw [bilinear,bilinear,bilinear,pair_sub_right,map_sub]

end GsqgSingular.LateLipschitz
