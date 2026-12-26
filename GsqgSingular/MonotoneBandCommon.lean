/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandUniform

@[expose] public section

/-!
# Common frequency cutoff and strip width

Fix q₀ > 0. The frequency rectangle, the upper bound for the strip
width and the dimensionless comparison constants can all be chosen
before choosing the exponent q in [q₀,1).
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

variable {q₀ q R c C : ℝ}

theorem uniform_far (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ q ∈ Ico q₀ 1, 5 * d q ≤ R ^ q * L q 1 1 := by
  obtain ⟨c,hc,hl⟩ := uniform_L_floor hq₀ 1
  obtain ⟨R,hR,hm⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hq₀.1).eventually (eventually_ge_atTop (5/c)))).exists
  refine ⟨R,hR,fun q hq => ?_⟩
  have hp := d_pos (q := q) ⟨hq₀.1.trans_le hq.1,hq.2⟩
  have h₁ := (div_le_iff₀ hc).mp (hm.trans (rpow_le_rpow_of_exponent_le hR.le hq.1))
  refine (mul_le_mul_of_nonneg_right h₁ hp.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl _ hq) (rpow_nonneg (zero_lt_one.trans hR).le _)

theorem uniform_gap_bound (hq : q ∈ Ioo (0:ℝ) 1) (hR : 1 < R)
    (hc : 0 < c) (hC : 0 < C) (hl : c * d q ≤ slope q R)
    (hu : L q 1 0 ≤ C * d q) :
    gap q R + d q + L q R 0 ≤
      (4 + 2*C*((7+2*R*C)/c + R) + R*C) * d q := by
  have hR' := zero_lt_one.trans hR
  have hd := d_pos hq
  have hs := slope_pos hq R
  have hL := L_nonneg hq 1 0
  have ha : R ^ q ≤ R := (rpow_le_rpow_of_exponent_le hR.le hq.2.le).trans_eq (rpow_one R)
  have hb : L q R 0 ≤ R * (C * d q) := by
    rw [L_at_zero hq hR'.le]
    exact mul_le_mul ha hu hL hR'.le
  have h₁ : (7*d q+2*L q R 0)/slope q R ≤ (7+2*R*C)/c := by
    rw [div_le_div_iff₀ hs hc]
    linarith only [mul_le_mul_of_nonneg_right hb hc.le,mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 7+2*R*C)]
  have h₂ := mul_le_mul hu (add_le_add h₁ ha)
    (by have := L_nonneg hq R 0; positivity) (mul_pos hC hd).le
  have he : gap q R = 3*d q + 2 * L q 1 0 * ((7*d q+2*L q R 0)/slope q R + R^q) := by
    unfold gap
    field_simp
  rw [he]
  linarith only [h₂,hb]

/-- The constants compare the heat increments directly to d(q). -/
structure CommonScales (q₀ R ε₀ c C : ℝ) : Prop where
  large : 1 < R
  width : 0 < ε₀
  low : 0 < c
  high : 0 < C
  scales : ∀ q ∈ Ico q₀ 1, ∀ ε ∈ Ioc 0 ε₀, Scales q R ε
  even_lower : ∀ q ∈ Ico q₀ 1, c * d q ≤ slope q R
  even_upper : ∀ q ∈ Ico q₀ 1, L q 1 0 ≤ C * d q
  odd_lower : ∀ q ∈ Ico q₀ 1, c * d q ≤ oddLow q R
  odd_upper : ∀ q ∈ Ico q₀ 1, oddHigh q ≤ C * d q
  gap_upper : ∀ q ∈ Ico q₀ 1, gap q R ≤ C * d q

theorem common_scales_exist (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) :
    ∃ R ε₀ c C : ℝ, CommonScales q₀ R ε₀ c C := by
  obtain ⟨R,hR,hfar⟩ := uniform_far hq₀
  have hR' := zero_lt_one.trans hR
  obtain ⟨a,ha,h₁⟩ := uniform_slope_floor hq₀ R
  obtain ⟨b,hb,h₂⟩ := uniform_odd_floor hq₀ hR'
  obtain ⟨C,hC,h₃⟩ := uniform_L_ceiling hq₀
  let G := 4 + 2*C*((7+2*R*C)/a + R) + R*C
  have hg : 0 < G := by unfold G; positivity
  have hq (q) (h : q ∈ Ico q₀ 1) : q ∈ Ioo (0:ℝ) 1 := ⟨hq₀.1.trans_le h.1,h.2⟩
  have hu (q) (h : q ∈ Ico q₀ 1) : gap q R + d q + L q R 0 ≤ G*d q :=
    uniform_gap_bound (hq q h) hR ha hC (h₁ _ h) (h₃ _ h)
  obtain ⟨X,hX,hXR,hXG⟩ := ((eventually_ge_atTop (5:ℝ)).and
    ((eventually_ge_atTop R).and ((tendsto_rpow_atTop hq₀.1).eventually
      (eventually_ge_atTop G)))).exists
  have hX' : 0 < X := hR'.trans_le hXR
  have hsup : 4*C ≤ max (4*C) G := le_max_left _ _
  refine ⟨R,(1/X)/2,min a b,max (4*C) G,hR,by positivity,lt_min ha hb,
    hg.trans_le (le_max_right _ _),?_,?_,?_,?_,?_,?_⟩
  · intro q h ε hε
    have hε' := hε.1
    have he : 2 * ε ≤ 1/X := by linarith [hε.2]
    have hx := (le_div_iff₀ hX').mp he
    refine ⟨hq _ h,hR,hfar _ h,hε',by nlinarith,by nlinarith,?_⟩
    have hX₁ : 1 ≤ X := by linarith
    have ht := hXG.trans (rpow_le_rpow_of_exponent_le hX₁ h.1)
    refine (hu _ h).trans ((mul_le_mul_of_nonneg_right ht (d_pos (hq _ h)).le).trans ?_)
    rw [div_eq_mul_inv,mul_comm (X ^ q),← inv_rpow (by positivity : 0 ≤ 2*ε)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hX'.le
      (by rw [← one_div,le_div_iff₀ (by positivity : 0 < 2*ε)]; linarith)
      (hq _ h).1.le) (d_pos (hq _ h)).le
  · exact fun q h => (mul_le_mul_of_nonneg_right (min_le_left _ _) (d_pos (hq _ h)).le).trans
      (h₁ q h)
  · exact fun q h => (h₃ q h).trans (mul_le_mul_of_nonneg_right
      (show C ≤ max (4*C) G by linarith only [hC,hsup]) (d_pos (hq _ h)).le)
  · exact fun q h => (mul_le_mul_of_nonneg_right (min_le_right _ _) (d_pos (hq _ h)).le).trans
      (h₂ q h)
  · intro q h
    linarith only [oddHigh_le_L (hq _ h),h₃ q h,
      mul_le_mul_of_nonneg_right hsup (d_pos (hq _ h)).le]
  intro q h
  linarith only [hu q h,L_nonneg (hq _ h) R 0,d_pos (hq _ h),
    mul_le_mul_of_nonneg_right (le_max_right (4*C) G) (d_pos (hq _ h)).le]

end GsqgSingular.Band
