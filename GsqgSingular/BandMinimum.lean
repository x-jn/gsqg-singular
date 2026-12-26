/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSpace

@[expose] public section

/-!
# Attainment and simplicity of the strip minimum

The minimizer is mean-normalized. It is unique with this normalization.
The proof works at the critical frequency and at zero horizontal frequency.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} {f g : ℝ → ℝ}

theorem Scales.tall (s : Scales q R ε) :
    2 * (7 * d q + 2 * L q R 0) ≤ gap q R := by
  have hq := s.exponent
  have hs : slope q R ≤ L q 1 0 := by
    have h := L_diff_lower hq le_rfl zero_le_one s.large.le (le_refl (0:ℝ)) (by norm_num)
    simpa only [zero_rpow hq.1.ne', one_rpow, sub_zero, one_mul, L_zero] using h
  have hc := slope_pos hq R
  have hR := s.Rpos
  have hM := L_nonneg hq R 0
  have hd := d_pos hq
  have h₁ := mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 7 * d q + 2 * L q R 0 + slope q R * R ^ q)
  have h₂ := mul_nonneg hc.le (mul_nonneg hc.le (rpow_nonneg s.Rpos.le q))
  apply le_of_mul_le_mul_right _ hc
  linarith only [gap_slope hq R, h₁,h₂]

theorem G_nonneg_zero (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ G q k v := by
  obtain rfl | h := hv.eq_or_lt
  · simp [G]
  exact G_nonneg hq k h

variable [IsProbabilityMeasure ν]

theorem D_rank (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) (x : Space ν) :
    gap q R / 2 * ‖x‖ ^ 2 ≤ D ν q k B x - m ν q k B * ‖x‖ ^ 2 +
      gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
  have h := D_gap s p (Lp.memLp x) hk hB.1
  rw [variance, mean_space, mass_space] at h
  have hl : gap q R / 2 ≤ gap q R + 3/4 * B - 2 * d q - m ν q k B := by
    linarith only [m_upper s p hk hB, s.tall, hB.1]
  linarith only [h, mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)]

/-- The actual real L² form has a simple ground state throughout the
entire frequency/shear rectangle, including the threshold. -/
theorem minimum (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    ∃ v : Space ν, ⟪e ν,v⟫_ℝ = 1 ∧
      (∀ y : Space ν, weak ν q k B 2 v y = m ν q k B * ⟪v,y⟫_ℝ) ∧
      ∀ x : Space ν, D ν q k B x = m ν q k B * ‖x‖ ^ 2 ↔ x = ⟪e ν,x⟫_ℝ • v := by
  obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 2
  let A := T - m ν q k B • Hilbert.J
  have ha (x y : Space ν) : A x y = T x y - m ν q k B * ⟪x,y⟫_ℝ := rfl
  have hae (x : Space ν) : A x x = D ν q k B x - m ν q k B * ‖x‖ ^ 2 := by
    rw [ha, hT, D, real_inner_self_eq_norm_sq]
  have has : Hilbert.Symm A := fun x y => by rw [ha, ha, hs x y, real_inner_comm x y]
  have hn (x : Space ν) : 0 ≤ A x x := by
    rw [hae, ← mass_space]
    exact sub_nonneg.mpr (m_test s p hk.1 hB.1 (Lp.memLp x))
  have ht (c : ℝ) (h : ∀ x, c * ‖x‖ ^ 2 ≤ A x x) : c ≤ 0 := by
    have hc : c + m ν q k B ≤ m ν q k B := by
      refine le_m fun f hf _ => ?_
      have hx := h (hf.toLp f)
      rw [hae, D, form_congr _ _ _ _ hf.coeFn_toLp, ← mass_toLp hf] at hx
      unfold D
      linarith only [hx]
    linarith only [hc]
  have hgap (x : Space ν) : gap q R / 2 * ‖x‖ ^ 2 ≤ A x x + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
    rw [hae]
    exact D_rank s p hk hB x
  obtain ⟨v,hv,he,hu⟩ := Hilbert.rank_one_minimum has hn ht s.gap_pos
    (half_pos s.gap_pos) hgap
  refine ⟨v,hv,fun y => ?_,fun x => ?_⟩
  · rw [weak_eq hs hT]
    exact sub_eq_zero.mp (he y)
  · rw [← hu x, hae, sub_eq_zero]

/-- Positivity of K removes the second component from the threshold
kernel. The first component spans an actual one-dimensional nullspace. -/
theorem threshold_nullspace (s : Scales q R ε) (p : Profile ε ν)
    (hb : 0 ≤ B) (hB : B < Bstar ν q) :
    ∃ v : Space ν, ⟪e ν,v⟫_ℝ = 1 ∧
      (∀ y : Space ν, weak ν q (kc ν q B) B 2 v y = 0) ∧
      ∀ x y : Space ν, block ν q (kc ν q B) B x y = 0 ↔
        x = ⟪e ν,x⟫_ℝ • v ∧ y = 0 := by
  have hr : B ∈ Icc 0 (Bstar ν q) := ⟨hb,hB.le⟩
  have hk := kc_pos s p hb hB
  have hm := kc_root s p hr
  obtain ⟨v,hv,he,hu⟩ := minimum s p ⟨hk.le,(kc_lt s p hb).le⟩ (shear_range s p hr)
  simp only [hm, zero_mul] at hu he
  refine ⟨v,hv,he,fun x y => ?_⟩
  rw [block, ← hu]
  have hx := m_test s p hk.le hb (Lp.memLp x)
  rw [hm, zero_mul] at hx
  constructor
  · intro h
    have h₁ := K_nonneg s p (Lp.memLp y) hk.le hb
    refine ⟨by linarith, ?_⟩
    by_contra hy
    have h₂ := K_pos s p (Lp.memLp y) hk hb (by
      rw [mass_space]
      exact sq_pos_of_pos (norm_pos_iff.mpr hy))
    linarith
  · rintro ⟨h,rfl⟩
    have h₁ : K ν q (kc ν q B) B (0 : Space ν) = 0 := (form_poly s p _ _ 0).zero
    rw [h,h₁,add_zero]

end GsqgSingular.Band
