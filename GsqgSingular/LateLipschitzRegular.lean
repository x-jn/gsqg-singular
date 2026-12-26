/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzWindow
public import GsqgSingular.LateLipschitzProduct
public import GsqgSingular.LateIterationPlain

@[expose] public section

/-!
# The two ordinary norms of the prepared background

A strong coefficient in the stretched kernel dominates the ordinary
total-order coefficient. The comparison is made for each mode before
summing, also on the overlap of the two time intervals.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator GraphKernel

open PacketBudget (windowCost gridWeight windowCost_nonneg)
open Carrier.Principal
open LateIteration (PlainSmall external)

variable {P : Moving} {G : Grid} {ε K ρ B c Δ C D R : ℝ} {m : ℕ}
  {S : P.Stretch} {F : P.Time → ℝ} {E : Set ℝ} [CompactSpace E]

theorem ordinary_high {ω : ℝ} (hω : 0 ≤ ω) (k : ℝ) (v : Jet (domain ε) (m+1)) :
    A 1 k (derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) v) ≤ high ω k v := by
  refine (A_le zero_le_one k _).trans (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (P_nonneg zero_le_one k) _))
  rw [norm_eq_sum]
  exact Finset.sum_le_sum fun i _ => by
    let u := derivativeCLM (domain ε) (m+1) (show i.val+1 ≤ m+1 from i.isLt) v
    have he := (norm_coord_le _ 1 0 u).trans (norm_le_A hω k u)
    have hi : shiftIndices (m+1) (show 0+m ≤ m+1 by omega) i =
        shiftIndices (m+1) (show i.val+1 ≤ m+1 from i.isLt) 0 := by
      apply Fin.ext
      change 0 + i.val = i.val + 0
      omega
    rw [coord_derivativeCLM,hi]
    exact he

theorem strong_sized {u : P.Paths G K (domain ε) m} (h : PreparedYoung.Strong P S C F u) :
    Sized P F C u := by
  obtain ⟨v,g,hs,hg,he,hv,hw⟩ := h
  refine ⟨g,hs,hg,he,fun i t => ?_⟩
  rw [hv,mul_comm (F t)]
  exact (mul_le_mul_of_nonneg_left (ordinary_high (S.pos t).le _ _)
    (multiplier_pos ..).le).trans (hw i t)

theorem Sized.plain {u : P.Paths G K E m} (hu : Sized P F C u)
    (hF : ∀ t, 0 ≤ F t) (hR : 0 ≤ R)
    (h : ∀ t, max 1 (S.lam t)^m * F t ≤ R) :
    PlainSmall S u (R*C) := by
  obtain ⟨g,hs,hg,he,hw⟩ := hu
  have h' := hs.hasSum.mul_left R
  have ht := mul_le_mul_of_nonneg_left he hR
  constructor
  · refine le_trans (hasSum_le (fun i => ?_) (hasSum_weight _) h') ht
    rw [S.coeff_toPlain]
    refine S.plainWeight_le (mul_nonneg hR (hg i)) fun t => ?_
    have hm := le_max_left 1 (S.lam t)
    have ha := Moving.A_compare hm (S.pos t).le zero_le_one
      (show S.lam t ≤ max 1 (S.lam t) * 1 by rw [mul_one]; exact le_max_right _ _)
      (G.freq i) (coeff u i t)
    refine (mul_le_mul_of_nonneg_left ha (multiplier_pos P K (G.freq i) t).le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (hw i t) (pow_nonneg (zero_le_one.trans hm) _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t) (hg i)
  · refine le_trans (hasSum_le (fun i => ?_) (hasSum_weight _) h') ht
    rw [external,YoungStrip.Late.normalize_coeff]
    refine Weights.envelope_le _ _ _ (mul_nonneg hR (hg i)) fun t => ?_
    rw [factor_eq,show (YoungStrip.Late.uniform P.W).w t = 1 from rfl,div_one]
    exact (hw i t).trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (hF t) (one_le_pow₀ (le_max_left _ _))).trans (h t)) (hg i))

def ordinaryPrice (m : ℕ) (ρ B C : ℝ) := (B * log 2) * (unitPrice m ρ * C)

theorem sized_harmonic (a : Admissible P.W K ρ) {p : ℤ} (hp : |G.freq p| = 1)
    (hb : CutBound G Δ 0 (m+1) K ρ B c) (S : P.Stretch)
    (U : C(P.Time,Jet (domain ε) m)) (V : P.Time → Jet (domain ε) (m+1))
    (hu : ∀ t, U t = derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (V t))
    (hC : 0 ≤ C) (hv : ∀ t : P.Time, max 1 (S.lam t) * ‖V t‖ ≤ C * F t) :
    Sized P F (ordinaryPrice m ρ B C) (a.mask G (domain ε) m (etaCoeff G Δ 0)
      (place G (ENNReal.ofReal K) P.W p U)) := by
  let D := etaCoeff G Δ 0
  have hD : Summable (windowCost G m K ρ D) :=
    Summable.of_nonneg_of_le (windowCost_nonneg _ _ _ _ _) (fun n => by
      unfold windowCost gridWeight PacketBudget.multiplier
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_succ _))
        (exp_pos _).le) (norm_nonneg _)) hb.summable
  have hr := mul_nonneg (unitPrice_pos m ρ).le hC
  obtain ⟨hg,he⟩ := PacketBudget.shift_sum hb.summable p (unitPrice m ρ * C)
  have ht : (∑' n, windowCost G (m+1) K ρ D n) ≤ B * log 2 := by simpa [D] using hb.total
  refine ⟨_,hg,fun l => mul_nonneg (windowCost_nonneg ..) hr,
    he.trans_le (mul_le_mul_of_nonneg_right ht hr),fun l t => ?_⟩
  rw [mask_place a hD,smul_apply,hu,← map_smul]
  have hh := ordinary_high (S.pos t).le (G.freq l) (D (l-p) • V t)
  refine (mul_le_mul_of_nonneg_left hh (multiplier_pos ..).le).trans
    ((shifted_high a hp (S.pos t).le (V t) D l t).trans ?_)
  exact (mul_le_mul_of_nonneg_left (hv t)
    (mul_nonneg (windowCost_nonneg ..) (unitPrice_pos m ρ).le)).trans_eq (by unfold D; ring)

theorem sized_principal (a : Admissible P.W K ρ)
    (hb : CutBound G Δ 0 (m+1) K ρ B c) (S : P.Stretch)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (U : C(P.Time,Jet (domain ε) m)) (V : P.Time → Jet (domain ε) (m+1))
    (hu : ∀ t, U t = derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (V t))
    (hC : 0 ≤ C) (hv : ∀ t : P.Time, max 1 (S.lam t) * ‖V t‖ ≤ C * F t) :
    Sized P F (2 * ordinaryPrice m ρ B C) (a.mask G (domain ε) m (etaCoeff G Δ 0)
      (ell G (ENNReal.ofReal K) P.W h₀ hε U)) := by
  have h₁ : |G.freq G.N| = 1 := by rw [freq_one,abs_one]
  have h₂ : |G.freq (-(G.N:ℤ))| = 1 := by rw [G.freq_neg,abs_neg,h₁]
  have hu' (t) : dual h₀ hε U t = derivativeCLM _ (m+1)
      (show 0+m ≤ m+1 by omega) (mirror h₀ hε (V t)) := by
    rw [dual_apply,hu]
    exact VerticalJet.ext _ _ fun i => ContinuousMap.ext fun y => rfl
  rw [two_mul,ell,map_add]
  exact (sized_harmonic a h₁ hb S U V hu hC hv).add
    (sized_harmonic a h₂ hb S (dual h₀ hε U)
      (fun t => mirror h₀ hε (V t)) hu' hC (fun t => by rw [mirror_norm]; exact hv t))

end GsqgSingular.LateLipschitz
