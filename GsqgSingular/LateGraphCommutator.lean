/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphDiagonal
public import GsqgSingular.LateGraphInverse

@[expose] public section

/-!
# Linear cutoff commutator

The translation estimate is applied at the output frequency. The
extra polynomial order is assigned to the cutoff. Its first moment
then supplies the full inverse-width gain.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Diagonal
open Horizontal Horizontal.VerticalJet Horizontal.Capped PacketBudget

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K C D Δ B B' c c' : ℝ} {i : ℕ} {G : Grid} {P : Moving}
  (F H : Diagonal P E m) (hK : 0 ≤ K)

include hK in
theorem weight_increment (hC : 0 ≤ C) (h : F.ShiftBound C) (k ξ : ℝ)
    (u : C(P.Time,Jet E m)) :
    weight P.W (ENNReal.ofReal K) (k+ξ) (F.atMode (k+ξ) u - F.atMode k u) ≤
      C * |ξ| * multiplier (m+1) K P.base ξ * weight P.W (ENNReal.ofReal K) k u := by
  have hc : 0 ≤ C * |ξ| * multiplier (m+1) K P.base ξ := by unfold multiplier; positivity
  refine Weights.envelope_le _ _ _ (mul_nonneg hc (weight_nonneg ..)) fun t => ?_
  have hf := factor_shift (P.admissible hK) k ξ t
  have hb := h k ξ u t
  have hw := (atFreq P.W (ENNReal.ofReal K) k).le_envelope k u t
  apply le_trans _ (mul_le_mul_of_nonneg_left hw hc)
  exact (mul_le_mul hf hb (A_nonneg zero_le_one ..)
    (mul_nonneg (exp_pos _).le ((atFreq P.W _ k).factor_pos k t).le)).trans_eq
      (by unfold multiplier; change _ = _ * (_ * A 1 k (u t)); ring)

theorem shift_increment (hC : 0 ≤ C) (h : F.ShiftBound C) (X : P.Paths G K E m)
    (n : ℤ) :
    ‖F.act G K ((P.admissible hK).shift G E m n X) -
      (P.admissible hK).shift G E m n (F.act G K X)‖ ≤
      C * |G.freq n| * gridWeight G (m+1) K P.base n * ‖X‖ := by
  have hs := (Equiv.addRight (-n)).hasSum_iff.mpr
    ((hasSum_weight X).mul_left (C * |G.freq n| * gridWeight G (m+1) K P.base n))
  refine hasSum_le ?_ (hasSum_weight _) hs
  intro j
  rw [coeff_sub,F.coefficient,Admissible.shift_coeff,Admissible.shift_coeff,F.coefficient]
  have hb := F.weight_increment hK hC h (G.freq (j-n)) (G.freq n) (coeff X (j-n))
  rw [← G.freq_add,sub_add_cancel] at hb
  exact hb

theorem commutator {z : ℤ → ℂ} (hC : 0 ≤ C) (h : F.ShiftBound C)
    (hs : Summable (windowCost G m K P.base z))
    (ht : Summable (derivativeCost G (m+1) K P.base z)) (X : P.Paths G K E m) :
    ‖F.act G K ((P.admissible hK).mask G E m z X) -
        (P.admissible hK).mask G E m z (F.act G K X)‖ ≤
      C * (∑' n, derivativeCost G (m+1) K P.base z n) * ‖X‖ := by
  have ha := P.admissible hK
  have hv := ((F.act G K).hasSum (ha.mask_apply hs X)).sub (ha.mask_apply hs (F.act G K X))
  refine hv.norm_le_of_bounded ((ht.hasSum.mul_left C).mul_right ‖X‖) ?_
  intro n
  simp only [map_smul,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left (F.shift_increment hK hC h X n) (norm_nonneg _)).trans_eq
    (by unfold derivativeCost windowCost; ring)

def localError (Δ : ℝ) (i : ℕ) (U X : P.Paths G K E m) :=
  F.act G K (localDx hK Δ i U X) -
    (P.admissible hK).mask G E m (etaCoeff G Δ i) (H.act G K X)

theorem error_split (Δ : ℝ) (i : ℕ) (U X : P.Paths G K E m) :
    F.localError H hK Δ i U X =
      (F.act G K ((P.admissible hK).mask G E m (etaCoeff G Δ i) X) -
        (P.admissible hK).mask G E m (etaCoeff G Δ i) (F.act G K X)) +
      (P.admissible hK).mask G E m (etaCoeff G Δ i) (F.act G K X - H.act G K X) +
      F.act G K ((P.admissible hK).mask G E m (dxCoeff G (etaCoeff G Δ i)) U) := by
  rw [localError,localDx,map_add,map_sub]
  abel

theorem error_bound (hC : 0 ≤ C) (h : F.ShiftBound C) (hD : 0 ≤ D) (hd : F.Close H D)
    (hb : CutBound G Δ i m K P.base B c) (hb' : CutBound G Δ i (m+1) K P.base B' c')
    (U X : P.Paths G K E m) :
    ‖F.localError H hK Δ i U X‖ ≤
      C * (B'/Δ) * ‖X‖ + B * Real.log ((i:ℝ)+2) * (D * ‖X‖) +
        F.cost * ((B/Δ) * ‖U‖) := by
  have ha := P.admissible hK
  obtain ⟨h₁,h₂,_⟩ := ha.mask_bounds hb E
  rw [F.error_split]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (F.commutator hK hC h hb.summable hb'.derivative X).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb'.first hC) (norm_nonneg _))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h₁ (F.close_bound H hD hd X) (norm_nonneg _) ((norm_nonneg _).trans h₁))
  exact (F.norm_apply _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ U).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
      F.nonneg)

variable {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  (O : Observation E m H') {R T V A₀ : ℝ} {N U X Y : P.Paths G K E m}

theorem error_Y (hC : 0 ≤ C) (h : F.ShiftBound C) (hD : 0 ≤ D) (hd : F.Close H D)
    (hb : CutBound G Δ i m K P.base B c) (hb' : CutBound G Δ i (m+1) K P.base B' c')
    (hu : P.Inverse O N U X Y A₀ R T V) (hΔ : 0 < Δ) (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    P.Y O (F.localError H hK Δ i U X) ≤
      P.yCost m * ((C * (B'/Δ) + B * Real.log ((i:ℝ)+2) * D) * (P.jetCost m * A₀) +
        F.cost * (B/Δ) * P.primitiveCost m A₀ R T V) * P.Y O N := by
  have hx : ‖X‖ ≤ P.jetCost m * A₀ * P.Y O N := by
    rw [mul_assoc]
    exact (P.Z_compare O X).2.trans (mul_le_mul_of_nonneg_left hu.graph (P.jetCost_pos _).le)
  have hlog := Real.log_nonneg (show 1 ≤ (i:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hh := F.error_bound H hK hC h hD hd hb hb' U X
  have he := hh.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hD) (by positivity)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.value (by positivity)) F.nonneg))
  exact (P.Y_upper O _).trans
    ((mul_le_mul_of_nonneg_left he (P.yCost_pos m).le).trans_eq (by ring))

end GsqgSingular.LateGraph.Moving.Diagonal
