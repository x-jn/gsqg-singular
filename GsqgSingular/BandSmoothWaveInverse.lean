/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothShift

@[expose] public section

/-! # Vertical jet bounds at the wave shifts -/

noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace GsqgSingular.Band
open Hyperplane

variable {ε q R c K l μ n : ℝ}

theorem fundamental_cost (hc : 0 < c) (hl : c ≤ l) (hu : l ≤ K) (hn : 1 ≤ n)
    (hμ : μ ∈ Ioc (0:ℝ) 1) :
    (1+n*(l*μ))/(n*(l*μ))^2 ≤ (1+K)/c^2 * (n*μ^2)⁻¹ := by
  have hl₀ := hc.trans_le hl
  have hn₀ := zero_lt_one.trans_le hn
  have hμ₀ := hμ.1
  have hK := hl₀.trans_le hu
  calc
    _ ≤ n*(1+K)/(n*(c*μ))^2 := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · rw [mul_add,mul_one]
        exact add_le_add hn (mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right hl₀.le hμ.2).trans hu) hn₀.le)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hl hμ₀.le) hn₀.le) _
    _ = _ := by field_simp

variable {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_wave_inverse (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ {μ l n j : ℝ} {x y : Space (density φ)}, Tuned (density φ) q R μ l →
      ⟪e (density φ),x⟫ = 1 → Mode (density φ) q l 0 μ x y →
      (|j| = 1 ∧ 2 ≤ n) ∨ (2 ≤ |j| ∧ 1 ≤ n) →
      JetInverse ε φ q (l*j) (n*(l*μ)) m (C * resolventWeight l μ n j) := by
  obtain ⟨A,hA,ha⟩ := smooth_resolvent s h m
  let K := kc (density φ) q 0
  let c := 3/4*K
  have hK : 0 < K := kc_pos s h.profile le_rfl (Bstar_pos s h.profile)
  have hc : 0 < c := mul_pos (by norm_num) hK
  let D := max 1 ((1+K)/c^2)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨A*D,mul_pos hA (zero_lt_one.trans_le hD),?_⟩
  intro μ l n j x y v hx hm hj
  have hn : 1 ≤ n := by rcases hj with h|h <;> linarith [h.2]
  have hp := mul_pos (v.pos s h.profile) v.small.1
  have hζ := mul_pos (zero_lt_one.trans_le hn) hp
  have hh : (|j| = 1 ∧ 2*(l*μ) ≤ n*(l*μ)) ∨ 2 ≤ |j| := by
    rcases hj with ⟨hj,hn'⟩|⟨hj,_⟩
    · exact Or.inl ⟨hj,mul_le_mul_of_nonneg_right hn' hp.le⟩
    exact Or.inr hj
  refine (ha v hx hm hζ.le hh).weaken ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [shiftCost,resolventWeight]
  split
  · exact (fundamental_cost hc v.lower v.upper hn v.small).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact le_mul_of_one_le_left (by positivity) hD

end GsqgSingular.Band
