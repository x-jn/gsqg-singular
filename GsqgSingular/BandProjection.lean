/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandComplex

@[expose] public section

/-!
# Energy on the two terminal hyperplanes

The graph components are written as (P,iQ). The symplectic annihilator
of either real mode is nonnegative for the full energy. On this plane
the energy controls the squared distance from the corresponding line.
-/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k B a : ℝ} {x y : Space ν}

theorem D_self (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (u : Space ν) :
    weak ν q k B 2 u u = D ν q k B u :=
  (form_poly s p k B 2).polar_self u

theorem K_self (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (u : Space ν) :
    weak ν q k B 0 u u = K ν q k B u :=
  (form_poly s p k B 0).polar_self u

theorem Mode.positive_pair (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0) :
    0 < ⟪x,y⟫_ℝ := by
  have hy := weak_K_pos s p hk hB (hm.y_ne_zero s p ha hx)
  rw [hm.1] at hy
  exact pos_of_mul_pos_right hy ha.le

theorem Mode.mean_ne (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0) :
    ⟪e ν,x⟫_ℝ ≠ 0 := by
  intro he
  have hd := D_mean_zero s p (Lp.memLp x) hk.le hB ((mean_space _).trans he)
  rw [← D_self s p, hm.2, real_inner_comm x y, mass_space] at hd
  have := d_pos s.exponent
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (hm.positive_pair s p hk hB ha hx)).not_ge
    (le_trans (by positivity) hd)

theorem Mode.block_shift (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (u v : Space ν) (c r : ℝ) (hr : r ^ 2 = c ^ 2) :
    block ν q k B (u - c • x : Space ν) (v - r • y : Space ν) =
      block ν q k B u v + 2 * a * (c * ⟪y,u⟫_ℝ - r * ⟪x,v⟫_ℝ) := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨T,hs',hT⟩ := form_bilinear s p k B 0
  simp only [block, D, K, ← hA, ← hT, Hilbert.sub_sq _ hs, Hilbert.sub_sq _ hs',
    ← weak_eq hs hA, ← weak_eq hs' hT, hm.1, hm.2, real_inner_comm y x, hr]
  ring

theorem Mode.plane_bound (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0)
    (u v : Space ν) (r : ℝ) (hr : r ^ 2 = 1) (h : ⟪y,u⟫_ℝ = r * ⟪x,v⟫_ℝ) :
    let c := ⟪e ν,u⟫_ℝ / ⟪e ν,x⟫_ℝ
    (3 / 4 * B + d q) * ‖u - c • x‖ ^ 2 +
      Klo q R k B * ‖v - (c * r) • y‖ ^ 2 ≤ block ν q k B u v := by
  intro c
  have hc : mean ν (u - c • x : Space ν) = 0 := by
    rw [mean_space, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _
      (hm.mean_ne s p hk hB ha hx), sub_self]
  have hR := (mode_in_band s p hk hB ha hx hm).trans (kc_lt s p hB)
  have hd := D_mean_zero s p (Lp.memLp _) hk.le hB hc
  have hK := K_coercive s p (Lp.memLp (v - (c*r) • y)) ⟨hk.le,hR.le⟩ hB
  rw [mass_space] at hd hK
  have he := hm.block_shift s p u v c (c*r) (by rw [mul_pow, hr, mul_one])
  rw [h, mul_assoc c r, sub_self, mul_zero, add_zero] at he
  exact (add_le_add hd hK).trans_eq he

theorem Mode.plane_nonneg (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0)
    (u v : Space ν) (h : ⟪y,u⟫_ℝ = ⟪x,v⟫_ℝ ∨ -⟪y,u⟫_ℝ = ⟪x,v⟫_ℝ) :
    0 ≤ block ν q k B u v := by
  obtain ⟨r,hr,h'⟩ : ∃ r : ℝ, r ^ 2 = 1 ∧ ⟪y,u⟫_ℝ = r * ⟪x,v⟫_ℝ := by
    rcases h with h | h
    · exact ⟨1,by norm_num,by rw [h,one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [← h]; ring⟩
  have := d_pos s.exponent
  have := Klo_pos s hk hB
  exact le_trans (by positivity) (hm.plane_bound s p hk hB ha hx u v r hr h')

end GsqgSingular.Band
