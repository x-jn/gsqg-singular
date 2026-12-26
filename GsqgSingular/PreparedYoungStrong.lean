/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMoment
public import GsqgSingular.GraphKernelStrong
public import GsqgSingular.LateGraphStretch

@[expose] public section

/-!
# Strong inputs to the late graph kernel

The estimate uses the physical horizontal scale inside the first-order
factor. The higher polynomial weight stays on the moving lattice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set Real
open scoped ENNReal
namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open PacketBudget (gridWeight)

variable {G : Grid} {ε K C D : ℝ} {P : Moving} {m : ℕ}
    {S : P.Stretch} {F H : P.Time → ℝ}

def Strong (P : Moving) (S : P.Stretch) (C : ℝ) (H : P.Time → ℝ)
    (u : P.Paths G K (domain ε) m) : Prop :=
  ∃ (V : ℤ → P.Time → Jet (domain ε) (m+1)) (g : ℤ → ℝ),
    Summable g ∧ (∀ i, 0 ≤ g i) ∧ (∑' i, g i) ≤ C ∧
    (∀ i t, Horizontal.Capped.coeff u i t =
      derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (V i t)) ∧
    ∀ i (t : P.Time), exp (P.radius t * height (ENNReal.ofReal K) (G.freq i)) *
      GraphKernel.high (S.lam t) (G.freq i) (V i t) ≤ g i * H t

theorem Strong.mono {u : P.Paths G K (domain ε) m} (h : Strong P S C F u)
    (hc : C ≤ D) (hf : ∀ t, F t ≤ H t) : Strong P S D H u := by
  obtain ⟨v,g,hs,hg,he,hv,hw⟩ := h
  exact ⟨v,g,hs,hg,he.trans hc,hv,fun i t =>
    (hw i t).trans (mul_le_mul_of_nonneg_left (hf t) (hg i))⟩

theorem high_polynomial {ω : ℝ} (hω : 0 ≤ ω) (k : ℝ) (v : Jet (domain ε) (m+1)) :
    GraphKernel.high ω k v ≤
      (m+1:ℝ) * ((1+|k|)^m * (Horizontal.P ω k * ‖v‖)) := by
  have hp := P_nonneg zero_le_one k
  let d := fun r : Fin (m+1) => derivativeCLM (domain ε) (m+1)
    (show r.val+1 ≤ m+1 from r.isLt)
  have he (r : Fin (m+1)) :
      A ω k (d r v) ≤ Horizontal.P ω k * ‖v‖ := by
    have h := A_le hω k (d r v)
    rw [pow_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (P_nonneg hω k))
    exact ((d r).le_opNorm v).trans ((mul_le_mul_of_nonneg_right
      (norm_derivativeCLM_le ..) (norm_nonneg _)).trans_eq (one_mul _))

  unfold GraphKernel.high GraphKernel.highSum
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => he r))
    (pow_nonneg hp m)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Horizontal.P,one_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem high_bound {ω : ℝ} (hω : 0 ≤ ω) (k : ℝ) (v : Jet (domain ε) (m+1)) :
    GraphKernel.high ω k v ≤
      ((m+1:ℝ) * max 1 ω) * ((1+|k|)^(m+1) * ‖v‖) := by
  have h₁ : Horizontal.P ω k ≤ max 1 ω * Horizontal.P 1 k := by
    unfold Horizontal.P
    rw [one_mul,mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (abs_nonneg _))
  refine (high_polynomial hω k v).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg v))
      (show 0 ≤ (1+|k|)^m by positivity)) (show 0 ≤ (m+1:ℝ) by positivity)).trans_eq ?_
  simp only [pow_succ,Horizontal.P,one_mul]
  ring

theorem Moment.strong {u : P.Paths G K (domain ε) (m+1)} (hu : Moment C F u)
    (S : P.Stretch) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hF : ∀ t, max 1 (S.lam t) * F t ≤ D * H t) :
    Strong P S (((m+1:ℝ)*D)*C) H (project u) := by
  obtain ⟨g,hs,hg,he,hw⟩ := hu
  have hm : 0 ≤ (m+1:ℝ) := by positivity
  refine ⟨fun i t => Horizontal.Capped.coeff u i t,_,hs.mul_left ((m+1:ℝ)*D),fun i => by
      exact mul_nonneg (mul_nonneg hm hD) (hg i),
    ?_,project_coeff u,fun i t => ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg hm hD)
  have hh := high_bound (S.pos t).le (G.freq i) (Horizontal.Capped.coeff u i t)
  rw [height_finite hK]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_

  calc
    _ = ((m+1:ℝ) * max 1 (S.lam t)) *
        (gridWeight G (m+1) K (P.W.ρ t) i * ‖Horizontal.Capped.coeff u i t‖) := by
      unfold gridWeight PacketBudget.multiplier
      change _ = ((m+1:ℝ) * max 1 (S.lam t)) *
        ((1+|G.freq i|)^(m+1) * exp (P.radius t * min |G.freq i| K) * ‖Horizontal.Capped.coeff u i t‖)
      ring
    _ ≤ ((m+1:ℝ) * max 1 (S.lam t)) * (g i * F t) :=
      mul_le_mul_of_nonneg_left (hw i t) (by positivity)
    _ = ((m+1:ℝ) * g i) * (max 1 (S.lam t) * F t) := by ring
    _ ≤ ((m+1:ℝ) * g i) * (D * H t) :=
      mul_le_mul_of_nonneg_left (hF t) (mul_nonneg hm (hg i))
    _ = _ := by ring

end GsqgSingular.PreparedYoung
