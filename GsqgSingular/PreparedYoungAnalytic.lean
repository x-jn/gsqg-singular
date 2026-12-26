/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungStrong
public import GsqgSingular.PreparedYoungRescale

@[expose] public section

/-!
# Keeping the physical wavelength of the slow graph

The first moment in the original clock controls the full differentiated
kernel after composition with a new clock. No uniform upper estimate on
the stretch is used in this passage.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal
namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P : Moving} {G : Grid} {S : P.Stretch} {m : ℕ}
    {U : Weights X} {ε K R M : ℝ} {J : ℝ≥0∞}
    {L : X → ℝ} {u : Space G J U (domain ε) m}

def AnalyticScale (R M : ℝ) (L : X → ℝ) (u : Space G J U (domain ε) m) : Prop :=
  (∀ t, 0 < L t) ∧ ∃ g : ℤ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧ (∑' i, g i) ≤ M ∧
    ∀ i t, exp (R*|G.freq i|) * Horizontal.P (L t) (G.freq i) * ‖Horizontal.Capped.coeff u i t‖ ≤ g i

theorem AnalyticScale.rows [Nonempty X] (h : AnalyticScale R M L u) : Rows R M u := by
  obtain ⟨hL,g,hs,hg,he,hw⟩ := h
  have hx (i : ℤ) : analyticRow R (G.freq i) (Horizontal.Capped.coeff u i) ≤ g i := by
    refine ciSup_le fun t => le_trans ?_ (hw i t)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (exp_pos _).le (one_le_P (hL t).le _)) (norm_nonneg _)
  have ha := Summable.of_nonneg_of_le (fun _ => analyticRow_nonneg ..) hx hs
  exact ⟨ha,(ha.tsum_le_tsum hx hs).trans he⟩


theorem analytic_price (P : Moving) (hR : P.base + m ≤ R) (K k : ℝ) (t : P.Time) :
    exp (P.radius t * height (ENNReal.ofReal K) k) * (1+|k|)^m ≤ exp (R*|k|) := by
  have hm : (1+|k|)^m ≤ exp |k| ^ m :=
    pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) m
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  refine (add_le_add (mul_le_mul (P.radius_bounds t).2 (height_le _ _)
    (height_nonneg ..) P.base_pos.le) le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hR (abs_nonneg _)

theorem Reclock.strong {u : Space G J U (domain ε) (m+1)}
    {v : P.Paths G K (domain ε) (m+1)} {τ : C(P.Time,X)}
    (h : Reclock τ u v) (hR : P.base + m ≤ R)
    (ha : AnalyticScale R M L u) (hM : 0 < M)
    (hL : ∀ t, S.lam t = L (τ t)) :
    Strong P S (m+1:ℝ) (fun _ => M) (project v) := by
  obtain ⟨_,g,hs,hg,he,hw⟩ := ha
  have hm : 0 ≤ (m+1:ℝ) := by positivity
  refine ⟨fun i t => Horizontal.Capped.coeff v i t,_,(hs.mul_left (m+1:ℝ)).div_const M,
    fun i => div_nonneg (mul_nonneg hm (hg i)) hM.le,
    ?_,project_coeff v,fun i t => ?_⟩
  · rw [tsum_div_const,tsum_mul_left]
    exact (div_le_iff₀ hM).mpr (mul_le_mul_of_nonneg_left he hm)
  rw [div_mul_cancel₀ _ hM.ne']
  have hh := high_polynomial (S.pos t).le (G.freq i) (Horizontal.Capped.coeff v i t)

  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [← mul_assoc,← mul_assoc]
  have hp := mul_nonneg (P_nonneg (S.pos t).le (G.freq i)) (norm_nonneg (Horizontal.Capped.coeff v i t))
  have ht := mul_le_mul_of_nonneg_right (analytic_price P hR K (G.freq i) t) hp
  rw [← mul_assoc,← mul_assoc (exp (R * |G.freq i|))] at ht
  refine ht.trans ?_
  rw [hL,h i,ContinuousMap.comp_apply]
  exact hw i (τ t)

theorem AnalyticScale.produce [Nonempty X] {u : Space G J U (domain ε) (m+1)}
    (ha : AnalyticScale R M L u) (hM : 0 < M)
    (hR : P.base + ((m+1:ℕ):ℝ) ≤ R) (K : ℝ) (τ : C(P.Time,X))
    (S : P.Stretch) (hL : ∀ t, S.lam t = L (τ t)) :
    ∃ v : P.Paths G K (domain ε) (m+1), Reclock τ u v ∧
      Strong P S (m+1:ℝ) (fun _ => M) (project v) := by
  obtain ⟨v,hv⟩ := ha.rows.produce (Reserve.moving P hR) τ (ENNReal.ofReal K)
  exact ⟨v,hv,hv.strong (by push_cast at hR; linarith only [hR]) ha hM hL⟩

end GsqgSingular.PreparedYoung
