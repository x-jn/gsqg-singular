/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileInstant
public import GsqgSingular.LateProfileDiagonal

@[expose] public section

/-!
# Summing time derivatives of the corrections

The additive correction is estimated before taking the next cutoff.
No product of N window norms occurs.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter
namespace GsqgSingular.LateProfile.Lattice.Instant
open Horizontal Horizontal.Capped LateGraph LateIteration

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Set ℝ} [CompactSpace E] {G : Grid} {K B c Δ R D C Y : ℝ} {m i N : ℕ}
    {P : Moving} {hK : 0 ≤ K}

def fee (R D C : ℝ) := R * (D*C + 1)

theorem fee_nonneg (hR : 0 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C) : 0 ≤ fee R D C := by
  unfold fee
  positivity

theorem iterates (O : Observation E m H) (s : P.Time) (hs : s.val ∈ P.J)
    (S : Scheme P G E m hK Δ) (r : Row P G K E m)
    (hR : S.scale.lam s ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hF : ∀ k (v : C(P.Time,VerticalJet.Jet E m)),
      A 1 k (S.full.atMode k v s) ≤ D * A 1 k (v s))
    (hx : ∀ u, (P.Z O).mass (S.X u) ≤ C * P.Y O u)
    (hr : P.r₀ * P.L^37 ≤ 1)
    (hB : 0 ≤ B) (hcut : ∀ j < N, CutBound G Δ (j+1) m K P.base B c)
    (hy : ∀ j < N, P.Y O (S.run r j).f ≤ (1/2:ℝ)^j * Y) :
    mass s (S.run r N).d ≤ mass s r.d +
      2 * (B * Real.log ((N:ℝ)+2)) * fee R D C * (P.w m s * Y) := by
  let L := B * Real.log ((N:ℝ)+2)
  let T := L * fee R D C * (P.w m s * Y)
  have hL : 0 ≤ L := mul_nonneg hB (Real.log_nonneg
    (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
  have hR₀ := (S.scale.pos s).le.trans hR
  have hf := fee_nonneg hR₀ hD hC
  have hw := (P.w_pos m s).le
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hL hf) (mul_nonneg hw hY)
  have hstep (j : ℕ) (hj : j < N) :
      mass s (S.run r (j+1)).d ≤ mass s (S.run r j).d + (1/2:ℝ)^j * T := by
    rw [(S.update r j).2.2]
    apply (add s _ _).trans
    apply add_le_add le_rfl
    refine (cutoff s hK (hcut j hj) _).trans ?_
    have hlog : B * Real.log ((↑(j+1:ℕ):ℝ)+2) ≤ L := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hB
      exact add_le_add (Nat.cast_le.mpr hj) le_rfl
    refine (mul_le_mul_of_nonneg_right hlog (nonneg _ _)).trans ?_
    have hfee : R * (D*C + P.r₀*P.L^37) ≤ fee R D C :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hR₀
    have hh := (velocity_bound O s hs S hR hD hF (S.run r j).f (hx _)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hfee hw) (hy j hj)
        (P.Y_nonneg O _) (mul_nonneg hf hw))
    refine (mul_le_mul_of_nonneg_left hh hL).trans_eq ?_
    unfold T
    ring
  have hsum (j : ℕ) (hj : j ≤ N) :
      mass s (S.run r j).d + 2*(1/2:ℝ)^j*T ≤ mass s r.d + 2*T := by
    induction j with
    | zero => rw [S.start,pow_zero,mul_one]
    | succ j ih =>
      rw [pow_succ]
      linarith only [hstep j hj,ih (Nat.le_of_succ_le hj)]
  have ht : 0 ≤ 2*(1/2:ℝ)^N*T := by positivity
  exact (le_add_of_nonneg_right ht).trans ((hsum N le_rfl).trans_eq (by unfold T L; ring))

end GsqgSingular.LateProfile.Lattice.Instant
