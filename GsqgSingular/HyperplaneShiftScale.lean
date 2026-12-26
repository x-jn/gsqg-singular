module

public import GsqgSingular.HyperplaneShort
public import GsqgSingular.HyperplaneShiftBand

@[expose] public section

/-!
# The two resolvent scales of the chosen wave

The spectral parameter is nλμ and the frequency is λ|j|. They remain
separate throughout. There is no upper bound on n or on the harmonic
number in the estimates.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set
open scoped RealInnerProductSpace
open Band (Scales Profile Space)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε : ℝ}

theorem fundamental_shift (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {l μ ζ : ℝ} {x y : Space ν},
      Tuned ν q R μ l → ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y →
      2 * (l * μ) ≤ |ζ| → ∀ X : Graph ν,
      ζ ^ 2 * ‖X‖ ≤ C * (1 + |ζ|) * ‖shift (atFrequency s p l 0) ζ X‖ := by
  obtain ⟨A,B,_,hB,hu⟩ := unstable_uniform s p
  obtain ⟨M,hM,hh⟩ := diagonal_uniform s p
  let m := Band.d q / (2 + 4 * Band.ratioK q R)
  have hm : 0 < m := by
    have := Band.d_pos s.exponent
    have := Band.ratioK_pos s
    unfold m
    positivity
  have hK := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hM₀ := zero_lt_one.trans_le hM
  refine ⟨(M+1) / m * (1+B) + 2 * (1 + Band.kc ν q 0*M) * B,by positivity,?_⟩
  intro l μ ζ x y v hx hmode hz X
  have hl := v.pos s p
  have h := hu hl v.small.1 hx hmode
  have h₁ := hh l 0 hl.le le_rfl
  rw [mul_zero,add_zero] at h₁
  exact h.toEigenpair.band_shift_bound hm h₁ ((abs_of_pos hl).trans_le v.upper)
    (mode_centre s p hl le_rfl v.small.1 hx hmode) hB h.sum
    (by rwa [abs_of_pos (mul_pos hl v.small.1)]) X

theorem high_shift (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {l μ j : ℝ}, Tuned ν q R μ l → 2 ≤ j → ∀ ζ : ℝ, ∀ X : Graph ν,
      (|ζ| + j) * ‖X‖ ≤ C * ‖shift (atFrequency s p (l*j) 0) ζ X‖ := by
  let K := Band.kc ν q 0
  have hK : 0 < K := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  obtain ⟨m,hm,hlo⟩ := diagonal_coercive s p (h := 3/2 * K) (by change K < _; linarith)
  obtain ⟨M,hM,hhi⟩ := diagonal_uniform s p
  have hM₀ := zero_lt_one.trans_le hM
  let c := min 1 (3/4 * K)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨((M+1)/m)/c,by positivity,?_⟩
  intro l μ j v hj ζ X
  have hl := v.pos s p
  have hj₀ : 0 < j := by linarith
  have hκ := mul_pos hl hj₀
  have hg : 3/2 * K ≤ l*j := by
    have hv : 3/4 * K ≤ l := v.lower
    linarith only [hv,mul_le_mul_of_nonneg_left hj hl.le]
  have hm' := hlo _ 0 hg le_rfl X
  have hh := hhi _ 0 hκ.le le_rfl
  rw [mul_zero,add_zero] at hm' hh
  have hu := shift_coercive (pairRotation _) (l*j) ζ hm hh X hm'
  rw [abs_of_pos hκ] at hu
  have hscale : c * (|ζ| + j) ≤ |ζ| + l * j := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans v.lower) hj₀.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans hu

private theorem wave_factor {n l μ ζ c K C U V : ℝ}
    (hc : 0 < c) (hl : c ≤ l) (hl' : l ≤ K) (hn : 2 ≤ n)
    (hμ : μ ∈ Ioc (0:ℝ) 1) (hζ : |ζ| = n * (l*μ))
    (hC : 0 < C) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : ζ ^ 2 * U ≤ C * (1+|ζ|) * V) :
    U ≤ C * (1+K) / c^2 * (n*μ^2)⁻¹ * V := by
  have hn₀ : 0 < n := by linarith
  have hl₀ := hc.trans_le hl
  have hμ₀ := hμ.1
  have h₁ : (n * (c * μ)) ^ 2 ≤ ζ ^ 2 := by
    rw [← sq_abs ζ,hζ]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl hμ₀.le) hn₀.le) 2
  have h₂ : 1 + |ζ| ≤ n * (1+K) := by
    rw [hζ,mul_add n 1,mul_one]
    exact add_le_add (by linarith only [hn])
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hl₀.le hμ.2).trans hl') hn₀.le)
  have h₃ := ((mul_le_mul_of_nonneg_right h₁ hU).trans h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC.le) hV)
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < n*μ^2),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c^2)]
  apply le_of_mul_le_mul_left _ hn₀
  linarith only [h₃]

def resolventWeight (l μ n j : ℝ) :=
  if |j| = 1 then (n*μ^2)⁻¹ else (n*(l*μ)+|j|)⁻¹

theorem wave_shift (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j ζ : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      |ζ| = n*(l*μ) → ∀ X : Graph ν, ‖X‖ ≤
        C * resolventWeight l μ n j * ‖shift (atFrequency s p (l*|j|) 0) ζ X‖ := by
  obtain ⟨C,hC,h₁⟩ := fundamental_shift s p
  obtain ⟨D,hD,h₂⟩ := high_shift s p
  let K := Band.kc ν q 0
  have hK : 0 < K := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  let c := 3/4*K
  have hc : 0 < c := by unfold c; positivity
  let B := C*(1+K)/c^2
  refine ⟨max B D,hD.trans_le (le_max_right _ _),?_⟩
  intro μ l n j ζ x y v hx hm hn hj hζ X
  have hμ := v.small.1
  have hl := v.pos s p
  have hn₀ : 0 < n := by linarith
  rcases hj with hj | hj
  · rw [resolventWeight,ite_eq_left hj,hj,mul_one]
    have hs : 2 * (l * μ) ≤ |ζ| := by
      rw [hζ]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    exact (wave_factor hc v.lower v.upper hn v.small hζ hC (norm_nonneg _) (norm_nonneg _)
      (h₁ v hx hm hs X)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) (norm_nonneg _))
  · have hj' : |j| ≠ 1 := by linarith only [hj]
    have hu := h₂ v hj ζ X
    rw [hζ] at hu
    rw [resolventWeight,ite_eq_right hj',← div_eq_mul_inv,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < n*(l*μ)+|j|),mul_comm]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end GsqgSingular.Hyperplane
