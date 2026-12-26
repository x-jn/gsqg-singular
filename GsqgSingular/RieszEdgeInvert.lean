/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEdgeTest

@[expose] public section

/-!
# The Taylor remainder with a displaced periodic threshold
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK edgeLower kc edgeSlope Level derivativeLow)

variable {α R ε a k t μ : ℝ} {n : ℕ} {φ : ℝ → ℝ}

private theorem left_invert {r H d c C : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) :
    ∃ D > 0, ∀ {x y t u : ℝ}, 0 ≤ x → u ∈ Icc 0 1 → d*x ≤ y →
      |t-y| * r ≤ H*u → |y-c*x| ≤ C*x^2 → |t/c-x| ≤ D*(t^2+u) := by
  let B := H/r
  let A := 2*(1+B^2)/d^2
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(B+C*A)/c,by positivity,?_⟩
  intro x y t u hx hu h₁ h₂ h₃
  have h₀ : |t-y| ≤ B*u := by
    rw [show B*u = H*u/r by unfold B; ring,le_div_iff₀ hr]
    exact h₂
  have he : x^2 ≤ A*(t^2+u) := by
    have hb : d*x ≤ t+B*u := by linarith only [h₁,(abs_le.mp h₀).1]
    have hs := pow_le_pow_left₀ (mul_nonneg hd.le hx) hb 2
    have hu' : u^2 ≤ u := by nlinarith [hu.1,hu.2]
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd)]
    linarith only [hs,sq_nonneg (t-B*u),mul_le_mul_of_nonneg_left hu' (sq_nonneg B),
      mul_nonneg (sq_nonneg B) (sq_nonneg t),hu.1]
  have ht := (abs_sub_le t y (c*x)).trans (add_le_add h₀ h₃)
  rw [show t/c-x = (t-c*x)/c by field_simp,abs_div,abs_of_pos hc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [ht,mul_le_mul_of_nonneg_left he hC.le,mul_nonneg hB.le (sq_nonneg t)]) hc.le

private theorem right_invert {r H d c : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hd : 0 < d) (hc : 0 < c) :
    ∃ D > 0, ∀ {x t u : ℝ}, 0 ≤ x → 0 ≤ t → d*x+t*r ≤ H*u →
      |t/c+x| ≤ D*(t^2+u) := by
  let D := H/d + (H/r)/c
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro x t u hx ht h
  have h₁ : x ≤ H/d*u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [h,mul_nonneg ht hr.le]
  have h₂ : t ≤ H/r*u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [h,mul_nonneg hd.le hx]
  rw [abs_of_nonneg (add_nonneg (div_nonneg ht hc.le) hx)]
  refine le_trans (b:=D*u) ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hD.le)
  unfold D
  exact (add_le_add (div_le_div_of_nonneg_right h₂ hc.le) h₁).trans_eq (by ring)

theorem edge_inversion (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hab : a < kc (density φ) (α-1) 0)
    {v z : Space (density φ)} (he : Level (density φ) (α-1) (kc (density φ) (α-1) 0) 0 0 v z) :
    let b := kc (density φ) (α-1) 0
    let c := edgeSlope (density φ) (α-1) b v z
    ∃ C > 0, ∀ {n : ℕ} {k t : ℝ}, 5*R < n → movingPrice α R n ≤ 1 →
      k ∈ Icc a R → t ∈ Icc 0 1 →
      ∀ M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k, ray (M.pencil t) = 0 →
      |k - (b-t/c)| ≤ C*(t^2 + movingPrice α R n) := by
  intro b c
  have hc : 0 < c := (Band.tauSq_left_derivative s p.profile le_rfl
    (Band.Bstar_pos s p.profile) he).1
  obtain ⟨r,hr,hr'⟩ := line_response_lower s p.profile
  obtain ⟨D,hD,hd⟩ := Band.tauSq_edge_expansion s p.profile h₀ le_rfl hab.le he
  have hE := errorFactor_pos (α-1) R a
  obtain ⟨A,hA,h₁⟩ := left_invert hr hE (Band.edgeLower_pos s h₀) hc hD
  obtain ⟨B,hB,h₂⟩ := right_invert hr hE (Band.derivativeLow_pos s) hc
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro n k t hn hw hk ht M hz
  have hk' := h₀.trans_le hk.1
  have hw' := (moving_small ha hu s p hk' hk.2 hn (by norm_num : |(2:ℝ)-1| ≤ 1)).nonneg
  rcases le_total k b with hb|hb
  · have hl := line_test_left ha hu s p h₀ hn hk M ht hz hb (@hr' k ⟨hk'.le,hk.2⟩)
    have hh := (Band.tauSq_distance s p.profile h₀ hk.1 le_rfl hb).1
    rw [show k-(b-t/c) = t/c-(b-k) by ring]
    exact (h₁ (sub_nonneg.mpr hb) ⟨hw',hw⟩ hh hl (hd k ⟨hk.1,hb⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (sq_nonneg _) hw'))
  · have hl := line_test_right ha hu s p h₀ hn hk M ht hz hb (@hr' k ⟨hk'.le,hk.2⟩)
    rw [show k-(b-t/c) = t/c+(k-b) by ring]
    exact (h₂ (sub_nonneg.mpr hb) ht.1 hl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (sq_nonneg _) hw'))

end GsqgSingular.Riesz
