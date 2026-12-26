/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszOperators

@[expose] public section

/-!
# Quantitative inversion at the fundamental and the higher harmonics
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density d)
open Hyperplane (Pair Symmetric ShiftBound)

variable {α R ε a k l c ζ μ t j M : ℝ}

def firstPrice (M c R : ℝ) := 2*M^2*(1+R)/c
def highPrice (M c a : ℝ) := 2*M^2/(min 1 a * min 1 (c^2) * c)

theorem firstPrice_pos (hM : 1 ≤ M) (hc : 0 < c) (ha : 0 < a) :
    0 < firstPrice M c a := by
  have hm := zero_lt_one.trans_le hM
  unfold firstPrice
  positivity

theorem highPrice_pos (hM : 1 ≤ M) (hc : 0 < c) (ha : 0 < a) :
    0 < highPrice M c a := by
  have hm := zero_lt_one.trans_le hM
  unfold highPrice
  positivity

theorem first_factor (hM : 1 ≤ M) (hc : 0 < c) (hp : 0 < k) (hk : k ≤ R)
    (hμ : 0 < μ) (ht : 2*(k*μ) ≤ |ζ|) :
    0 < ζ^2+k^2*(-(μ^2)) ∧
      M*(|ζ|+|k| * M)/((ζ^2+k^2*(-(μ^2)))*c) ≤ firstPrice M c R * ((1+|ζ|)/|ζ|^2) := by
  have hm := zero_lt_one.trans_le hM
  have hR := hp.trans_le hk
  have hz := (by positivity : 0 < 2*(k*μ)).trans_le ht
  have he : |ζ|^2 ≤ 2*(ζ^2+k^2*(-(μ^2))) := by
    linarith only [sq_abs ζ,pow_le_pow_left₀ (by positivity) ht 2,sq_nonneg (k*μ)]
  have hd : 0 < ζ^2+k^2*(-(μ^2)) := by linarith only [he,sq_pos_of_pos hz]
  have hu : M*(|ζ|+|k| * M) ≤ M^2*(1+R)*(1+|ζ|) := by
    rw [abs_of_pos hp,sq M,mul_assoc M M,mul_assoc M]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have h₁ := le_mul_of_one_le_left (abs_nonneg ζ) hM
    have h₂ := mul_le_mul_of_nonneg_right hk hm.le
    have h₃ : 0 ≤ M*R*|ζ| := by positivity
    linarith only [h₁,h₂,h₃,hm]
  refine ⟨hd,?_⟩
  rw [firstPrice,div_mul_div_comm,div_le_div_iff₀ (mul_pos hd hc) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ c*|ζ|^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ M^2*(1+R)*(1+|ζ|)*c by positivity)
  linarith only [h₁,h₂]

theorem high_factor (hM : 1 ≤ M) (hc : 0 < c) (ha : 0 < a) (hl : a ≤ l)
    (hj : 0 < j) (hk : k = j*l) :
    0 < ζ^2+k^2*c^2 ∧
      M*(|ζ|+|k| * M)/((ζ^2+k^2*c^2)*c) ≤ highPrice M c a * (|ζ|+j)⁻¹ := by
  have hl' := ha.trans_le hl
  have hm := zero_lt_one.trans_le hM
  have hp : 0 < k := hk.symm ▸ mul_pos hj hl'
  have hd : 0 < ζ^2+k^2*c^2 := by positivity
  let A := min 1 a
  let B := min 1 (c^2)
  have hA : 0 < A := lt_min zero_lt_one ha
  have hB : 0 < B := lt_min zero_lt_one (by positivity)
  have h₁ : A * (|ζ|+j) ≤ |ζ|+k := by
    rw [mul_add,hk,mul_comm j]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hl) hj.le)
  have h₂ : M*(|ζ|+|k| * M) ≤ M^2*(|ζ|+k) := by
    rw [abs_of_pos hp,sq,mul_assoc M M,mul_add M |ζ| k,mul_comm k]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (abs_nonneg _) hM)
      le_rfl) hm.le
  have h₃ : B*(|ζ|+k)^2 ≤ 2*(ζ^2+k^2*c^2) := by
    have h₄ : (|ζ|+k)^2 ≤ 2*(ζ^2+k^2) := by linarith only [sq_abs ζ,sq_nonneg (|ζ|-k)]
    have h₅ := mul_le_of_le_one_left (sq_nonneg ζ) (show B ≤ 1 from min_le_left _ _)
    have h₆ := mul_le_mul_of_nonneg_right (show B ≤ c^2 from min_le_right _ _) (sq_nonneg k)
    linarith only [h₅,h₆,mul_le_mul_of_nonneg_left h₄ hB.le]
  refine ⟨hd,?_⟩
  change _ ≤ 2*M^2/(A*B*c) * (|ζ|+j)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < |ζ|+j),
    le_div_iff₀ (by positivity : 0 < A*B*c),div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos hd hc)]
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₁ (by positivity) (by positivity))
    (show 0 ≤ B*c by positivity)
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ M^2*c by positivity)]

theorem enlarge_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {B C : ℝ} (h : ShiftBound A ζ B) (he : B ≤ C) : ShiftBound A ζ C := by
  intro g
  obtain ⟨f,hf,hb,hu⟩ := h g
  exact ⟨f,hf,hb.trans (mul_le_mul_of_nonneg_right he (norm_nonneg g)),hu⟩

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}

theorem Operators.shift (H : Operators ν α L k) (hc : 0 < c)
    (hd : ‖op H.A‖ ≤ M) (hk : ‖op H.K‖ ≤ M)
    {τ : ℝ} (hs : squaredGap (op H.A) (op H.K) c τ) (hg : 0 < ζ^2+k^2*τ) :
    ShiftBound H.generator ζ (M*(|ζ|+|k| * M)/((ζ^2+k^2*τ)*c)) := by
  have hl (x : Space ν) : c*‖x‖^2 ≤ H.K x x := (hs.1 x).trans_eq (op_inner _ _ _)
  exact hs.shift_bound hc (op_symm H.A_symm) (op_symm H.K_symm) hd hk
    (op_surjective (op_coercive hc hl)) hg

theorem Operators.high_shift (H : Operators ν α L k) (hc : 0 < c) (hM : 1 ≤ M)
    (hd : ‖op H.A‖ ≤ M) (hk : ‖op H.K‖ ≤ M)
    (hg : Gap ν α L k c) (ha : 0 < a) (hl : a ≤ l)
    (hj : 0 < j) (he : k = j*l) (ζ : ℝ) :
    ShiftBound H.generator ζ (highPrice M c a * (|ζ|+j)⁻¹) := by
  obtain ⟨h₁,h₂⟩ := high_factor (ζ:=ζ) hM hc ha hl hj he
  exact enlarge_shift (H.shift hc hd hk (H.gap hg hc) h₁) h₂

theorem MovingBlock.first_shift {n : ℕ} (H : MovingBlock ν α c n k) {g r : ℝ}
    (hr : 0 < r) (hgap : ∀ x, r * ‖x‖^2 ≤ H.A x x + g * ⟪Band.e ν,x⟫^2)
    (hat : AtRate ν (periodicWeak ν α (movingLength n k) k) μ)
    (hM : 1 ≤ M) (hd : ‖op H.A‖ ≤ M) (hk : ‖op H.K‖ ≤ M)
    (hp : 0 < k) (hl : k ≤ R) (hμ : 0 < μ) (ht : 2*(k*μ) ≤ |ζ|) :
    ShiftBound H.operators.generator ζ (firstPrice M c R * ((1+|ζ|)/|ζ|^2)) := by
  obtain ⟨h₁,h₂⟩ := first_factor hM H.floor_pos hp hl hμ ht
  exact enlarge_shift (H.operators.shift H.floor_pos hd hk (H.tuned_gap hr hgap hat) h₁) h₂

end GsqgSingular.Riesz
