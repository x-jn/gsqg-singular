/- The asymmetric norm follows Jianuo Xu, x-jn/gsqg-blowup,
   Gsqg/EvolutionFrozen.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. The perturbation estimates use the singular-strip form operators. -/
module

public import GsqgSingular.HyperplaneUniform

@[expose] public section

/-!
# The perturbation estimate in `ev:short`

Use the frequency-weighted operator bounds before introducing the asymmetric
norm. The apparent singularity as the harmonic tends to zero cancels against
the harmonic factor in both component equations.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory
open Band (Space Scales Profile formOp)

variable {E : Type*} [NormedAddCommGroup E] {κ : ℝ}

def star (κ : ℝ) (X : Pair E) := (1 + κ⁻¹) * ‖X.fst‖ + ‖X.snd‖

theorem norm_le_star (hκ : 0 < κ) (X : Pair E) : ‖X‖ ≤ star κ X := by
  calc
    _ ≤ ‖X.fst‖ + ‖X.snd‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith only [mul_nonneg (norm_nonneg X.fst) (norm_nonneg X.snd)]
    _ ≤ _ := add_le_add
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (inv_nonneg.mpr hκ.le))) le_rfl

theorem star_nonneg (hκ : 0 < κ) (X : Pair E) : 0 ≤ star κ X :=
  (norm_nonneg X).trans (norm_le_star hκ X)

theorem star_le (hκ : 0 < κ) (X : Pair E) : star κ X ≤ (2 + κ⁻¹) * ‖X‖ := by
  unfold star
  linarith only [mul_le_mul_of_nonneg_left (WithLp.norm_fst_le E X)
    (show 0 ≤ 1 + κ⁻¹ by positivity), WithLp.norm_snd_le E X]

theorem star_add (hκ : 0 < κ) (X Y : Pair E) :
    star κ (X + Y) ≤ star κ X + star κ Y := by
  simp only [star, WithLp.add_fst, WithLp.add_snd]
  linarith only [mul_le_mul_of_nonneg_left (norm_add_le X.fst Y.fst)
    (show 0 ≤ 1 + κ⁻¹ by positivity), norm_add_le X.snd Y.snd]

theorem star_sub (hκ : 0 < κ) (X Y : Pair E) :
    star κ (X - Y) ≤ star κ X + star κ Y := by
  simpa only [star, sub_eq_add_neg, WithLp.neg_fst, WithLp.neg_snd, norm_neg]
    using star_add hκ X (-Y)

theorem star_continuous (κ : ℝ) : Continuous (star (E := E) κ) :=
  (continuous_const.mul (WithLp.continuous_fst 2 E E).norm).add (WithLp.continuous_snd 2 E E).norm

variable [InnerProductSpace ℝ E]

theorem star_smul (κ r : ℝ) (X : Pair E) : star κ (r • X) = |r| * star κ X := by
  simp only [star, WithLp.smul_fst, WithLp.smul_snd, norm_smul, Real.norm_eq_abs]
  ring

/-- The block norm estimate also applies to differences of the two
frequency-weighted blocks. -/
theorem generator_sub_bound {D K D' K' : E →L[ℝ] E} {k h M : ℝ}
    (hD : ‖k • D - h • D'‖ ≤ M) (hK : ‖k • K - h • K'‖ ≤ M) :
    ‖generator (pairRotation E) k (block D K) -
      generator (pairRotation E) h (block D' K')‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD) (fun X => ?_)
  change ‖generator (pairRotation E) k (block D K) X -
    generator (pairRotation E) h (block D' K') X‖ ≤ M * ‖X‖
  rw [generator_apply, generator_apply, ← map_smul (pairRotation E).op,
    ← map_smul (pairRotation E).op, ← map_sub, Rotation.norm]
  exact (block (k • D - h • D') (k • K - h • K')).le_of_opNorm_le (block_norm hD hK) X

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}

/-- Generator for fixed scalar parameters in the two real graph coordinates. -/
def atFrequency (s : Scales q R ε) (p : Profile ε ν) (κ B : ℝ) :=
  generator (pairRotation _) κ (diagonal s p κ B)

/-- Both operator differences contain a factor `k`, including at `k = 0`. -/
theorem harmonic_bound (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l m B : ℝ, 0 ≤ k → 0 ≤ l → 0 ≤ m →
      ‖atFrequency s p (m * k) B - atFrequency s p (l * k) 0‖ ≤
        k * (C * |m - l| + 5 / 4 * m * |B|) := by
  obtain ⟨D, hD₀, hD⟩ := Band.formOp_harmonic_bound s p (by norm_num : (2:ℝ) ∈ Icc 0 2)
  obtain ⟨K, hK₀, hK⟩ := Band.formOp_harmonic_bound s p (by norm_num : (0:ℝ) ∈ Icc 0 2)
  refine ⟨max D K, by positivity, fun k l m B hk hl hm => ?_⟩
  unfold atFrequency diagonal
  apply generator_sub_bound
  · exact (hD k l m B hk hl hm).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) le_rfl) hk)
  · exact (hK k l m B hk hl hm).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) le_rfl) hk)

/-- The starred loss stays bounded for arbitrarily small harmonics. -/
theorem star_harmonic_bound (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l m B : ℝ, 0 < k → 0 < l → 0 ≤ m → ∀ X : Pair (Space ν),
      star (l * k) ((atFrequency s p (m * k) B - atFrequency s p (l * k) 0) X) ≤
        (2 * k + l⁻¹) * (C * |m - l| + 5 / 4 * m * |B|) * ‖X‖ := by
  obtain ⟨C, hC, h⟩ := harmonic_bound s p
  refine ⟨C, hC, fun k l m B hk hl hm X => ?_⟩
  let T := atFrequency s p (m * k) B - atFrequency s p (l * k) 0
  have hT := T.le_of_opNorm_le (h k l m B hk.le hl.le hm) X
  refine (star_le (mul_pos hl hk) (T X)).trans
    ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_)
  have he : (2 + (l * k)⁻¹) * k = 2 * k + l⁻¹ := by
    rw [add_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
  rw [← mul_assoc, ← mul_assoc, he]

/-- The perturbation half of `ev:short`, with an arbitrary uniform error
`η` in the scale and shear. In the application `η = Q^(-1/2)`. -/
theorem short_perturbation (s : Scales q R ε) (p : Profile ε ν)
    {l₀ : ℝ} (hl₀ : 0 < l₀) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a t δ k l η : ℝ} (w : Schedule a t δ)
      (hk : k ∈ Ioc (0:ℝ) (7/2)), l₀ ≤ l → ∀ r ∈ Icc a t, w.lam r ≤ M →
      |w.lam r - l| + w.shear r ≤ η → ∀ X : Pair (Space ν),
      star (l * k) (((w.evolution s p hk.1.le).A r - atFrequency s p (l * k) 0) X) ≤
        C * η * ‖X‖ := by
  obtain ⟨C, hC, h⟩ := star_harmonic_bound s p
  let D := max C (5 / 4 * M)
  have hd : 0 < D := hC.trans_le (le_max_left _ _)
  refine ⟨(7 + l₀⁻¹) * D, by positivity, ?_⟩
  intro a t δ k l η w hk hl r hr hm hη X
  have hl' := hl₀.trans_le hl
  have hm' := w.lam_nonneg r hr
  have hb := w.shear_nonneg r hr
  have h₁ := h k l (w.lam r) (w.shear r) hk.1 hl' hm' X
  rw [abs_of_nonneg hb] at h₁
  have h₂ : C * |w.lam r - l| + 5 / 4 * w.lam r * w.shear r ≤ D * η := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hη hd.le)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 5/4)).trans
        (le_max_right _ _)) hb)
  have h₃ : 2 * k + l⁻¹ ≤ 7 + l₀⁻¹ :=
    add_le_add (by linarith only [hk.2]) (inv_anti₀ hl₀ hl)
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc (7 + l₀⁻¹)]
  exact mul_le_mul h₃ h₂ (by positivity) (by positivity)

end GsqgSingular.Hyperplane
