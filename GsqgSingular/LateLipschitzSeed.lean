/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateStartMask
public import GsqgSingular.CarrierPrincipalClock

@[expose] public section

/-!
# The first localized harmonic on the two time intervals

The window uses index zero throughout. Its norm costs B log 2,
and the derivative on the primitive costs only B / Δ.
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

open Carrier.Principal
open PreparedYoung.Packet (win dx norm_win norm_dx)
open LateStart (Clip)

variable {P : Moving} {G : Grid} {K Δ ε B c R M : ℝ} {m i : ℕ}
  {E : Set ℝ} [CompactSpace E]

theorem first_slice {J : Set ℝ} (d : Clip P J)
    (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hB : 0 ≤ B) (hΔ : 1 ≤ Δ) {u v : P.Paths G K E m}
    (hu : P.sliceMass J u ≤ M) (hv : P.sliceMass J v ≤ M) :
    P.sliceMass J (win (P.admissible hK) Δ u + dx (P.admissible hK) Δ v) ≤
      (B * log 2 + B) * M := by
  have hw : P.sliceMass J (win (P.admissible hK) Δ u) ≤ B * log 2 * P.sliceMass J u := by
    rw [← d.exact_norm,← d.exact_norm,win,d.mask_commute hK hb.summable]
    exact norm_win _ hb _
  have hd : P.sliceMass J (dx (P.admissible hK) Δ v) ≤ B/Δ * P.sliceMass J v := by
    rw [← d.exact_norm,← d.exact_norm,dx,d.mask_commute hK hb.dx.1]
    exact norm_dx _ hb _
  have hs (x y : P.Paths G K E m) :
      P.sliceMass J (x+y) ≤ P.sliceMass J x + P.sliceMass J y := by
    simp only [← d.exact_norm,Clip.apply,map_add]
    exact norm_add_le _ _
  rw [add_mul]
  refine (hs ..).trans ?_
  exact add_le_add
    (hw.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg hB (log_nonneg (by norm_num)))))
    (hd.trans (mul_le_mul (div_le_self hB hΔ) hv (LateStart.slice_nonneg ..) hB))

def seedPrice (m : ℕ) (R B : ℝ) := (B * log 2 + B) * (2 * Real.exp R * 2^m)

theorem seedPrice_nonneg (m : ℕ) (R : ℝ) (hB : 0 ≤ B) :
    0 ≤ seedPrice m R B :=
  mul_nonneg (add_nonneg (mul_nonneg hB (log_nonneg (by norm_num))) hB) (by positivity)

theorem seed_slice (P : Moving) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (G : Grid) (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hB : 0 ≤ B) (hΔ : 1 ≤ Δ) {J : Set ℝ} (d : Clip P J)
    {U : C(P.Time,Jet (domain ε) m)} (hf : P.f ≤ R) (hM : 0 ≤ M)
    (hv : ∀ t : P.Time, (t:ℝ) ∈ J → ‖U t‖ ≤ M * P.allowance t) :
    let F := win (P.admissible hK) Δ (ell G (ENNReal.ofReal K) P.W h₀ hε U) +
      dx (P.admissible hK) Δ (primitive G (ENNReal.ofReal K) P.W h₀ hε U)
    P.sliceMass J F ≤ seedPrice m R B * M := by
  intro F
  rw [seedPrice,mul_assoc]
  exact first_slice d hK hb hB hΔ
    (Carrier.Principal.slice_bound h₀ hε G P U hf hM hv) (slice_primitive h₀ hε G P U hf hM hv)

theorem seed_mass (P : Moving) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (G : Grid) (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hB : 0 ≤ B) (hΔ : 1 ≤ Δ) {u : Jet (domain ε) m}
    {U : C(P.Time,Jet (domain ε) m)}
    (h : InTime P i u U) (hf : P.f ≤ R) (hu : ‖u‖ ≤ M)
    (hQ : 1 ≤ P.Q) (hc : seedPrice m R B ≤ P.Q) :
    let F := win (P.admissible hK) Δ (ell G (ENNReal.ofReal K) P.W h₀ hε U) +
      dx (P.admissible hK) Δ (primitive G (ENNReal.ofReal K) P.W h₀ hε U)
    P.sliceMass P.I F ≤ P.Q^(i+1) ∧ P.sliceMass P.J F ≤ seedPrice m R B * (1+M) := by
  intro F
  have hq := pow_nonneg P.Qpos.le i
  have hM := (norm_nonneg _).trans hu
  constructor
  · rw [pow_succ']
    refine (seed_slice P h₀ hε G hK hb hB hΔ (Clip.early P) (U := U) hf hq ?_).trans
      (mul_le_mul_of_nonneg_right hc hq)
    intro t ht
    rw [P.allowance_early ht.2]
    exact h.1 t ht
  refine seed_slice P h₀ hε G hK hb hB hΔ (Clip.late P) (U := U) hf (by positivity) ?_
  intro t ht
  rw [P.allowance_late ht.1]
  exact h.late hQ hu t ht

end GsqgSingular.LateLipschitz
