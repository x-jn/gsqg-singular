module

public import GsqgSingular.HyperplaneLine
public import GsqgSingular.BandRigidity

@[expose] public section

/-!
# The unstable frozen group of the strip

The spectral hypotheses of the projection estimates are proved from
the weak band equations. The constants are uniform all the way from
the long-wave endpoint to the upper collision.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open scoped RealInnerProductSpace
open Band (Space Scales Profile Mode formOp)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k B a : ℝ} {x y : Space ν}

theorem mode_eigenpair (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0) (hm : Mode ν q k B a x y) :
    Eigenpair (pairRotation _) k (diagonal s p k B) (k * a)
      (growing x y) (modeTerminal x y) := by
  have hK : formOp s p k B 0 y = a • x :=
    ext_inner_right ℝ fun z => by rw [Band.formOp_inner, hm.1, real_inner_smul_left]
  have hD : formOp s p k B 2 x = -a • y :=
    ext_inner_right ℝ fun z => by rw [Band.formOp_inner, hm.2, real_inner_smul_left]
  refine ⟨block_symmetric (Band.formOp_symmetric s p _ _ 2)
    (Band.formOp_symmetric s p _ _ 0), ?_, ?_, ?_⟩
  · rw [lines_pairing]
    exact mul_ne_zero (by norm_num) (hm.positive_pair s p hk hB ha hx).ne'
  · change WithLp.toLp 2 (k • formOp s p k B 0 y, k • (-formOp s p k B 2 x)) =
      WithLp.toLp 2 ((k * a) • x, (k * a) • y)
    rw [hK, hD, neg_smul, neg_neg, smul_smul, smul_smul]
  · change WithLp.toLp 2 (k • formOp s p k B 0 (-y), k • (-formOp s p k B 2 x)) =
      WithLp.toLp 2 ((-(k * a)) • x, (-(k * a)) • (-y))
    simp only [map_neg, hK, hD, neg_smul, neg_neg, smul_neg, smul_smul]

theorem mode_centre (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : ⟪Band.e ν,x⟫ = 1)
    (hm : Mode ν q k B a x y) (X : Pair (Space ν))
    (hd : bracket (pairRotation _) (modeTerminal x y) X = 0)
    (hg : bracket (pairRotation _) (growing x y) X = 0) :
    Band.d q / (2 + 4 * Band.ratioK q R) * ‖X‖ ^ 2 ≤ energy (diagonal s p k B) X := by
  rw [modeTerminal_bracket] at hd
  rw [growing_bracket] at hg
  have h := hm.center s p hk hB ha hx X.fst X.snd (by linarith only [hd,hg])
    (by linarith only [hd,hg])
  have := Band.ratioK_pos s
  rw [diagonal_energy, WithLp.prod_norm_sq_eq_of_L2, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm (Band.block _ _ _ _ _ _)]
  exact h

theorem mode_rate_le (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0) (hm : Mode ν q k B a x y) :
    a ≤ ‖diagonal s p k B‖ := by
  have h := mode_eigenpair s p hk hB ha hx hm
  have hg : growing x y ≠ 0 := fun hz => hx (congrArg (fun v : Pair (Space ν) => v.fst) hz)
  have hl := (atFrequency s p k B).le_of_opNorm_le
    (generator_norm _ k (diagonal s p k B)) (growing x y)
  rw [atFrequency, h.grow, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hk ha),
    abs_of_pos hk] at hl
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hl (norm_pos_iff.mpr hg)) hk

/-- A single constant for the two real eigenvectors at zero shear. -/
theorem mode_line_uniform (s : Scales q R ε) (p : Profile ε ν) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {k a : ℝ} {x y : Space ν},
      0 < k → 0 < a → ⟪Band.e ν,x⟫ = 1 → Mode ν q k 0 a x y → LineData k a A x y := by
  obtain ⟨C, hC, hnorm⟩ := diagonal_uniform s p
  let Y := Real.sqrt (Band.ratioK q R)
  let Z := Real.sqrt (4 * Band.d q / Band.oddLow q R)
  let A := C + R + 2 + Y + Z + Band.Khi q R 0
  have hY := Real.sqrt_nonneg (Band.ratioK q R)
  have hZ := Real.sqrt_nonneg (4 * Band.d q / Band.oddLow q R)
  have hK := Band.Khi_pos s s.Rpos (le_refl 0)
  have hR := s.Rpos
  have h₀ : C ≤ A ∧ R ≤ A ∧ 2 ≤ A ∧ Y ≤ A ∧ Z ≤ A ∧ Band.Khi q R 0 ≤ A := by
    unfold A Y Z
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hA := hC.trans h₀.1
  refine ⟨A,hA,?_⟩
  intro k a x y hk ha hx hm
  have hx' : x ≠ 0 := by intro hz; simp [hz] at hx
  have hq := hm.positive_pair s p hk le_rfl ha hx'
  have hr := ((Band.mode_in_band s p hk le_rfl ha hx' hm).trans (Band.kc_lt s p le_rfl)).le
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hm.bounds s p hk le_rfl ha hx
  obtain ⟨hCA,hRA,h2A,hYA,hZA,hKA⟩ := h₀
  refine ⟨hk,ha,hA,hr.trans hRA,?_,abs_pos.mpr hq.ne',?_,?_,?_,?_⟩
  · have h := hnorm k 0 hk.le le_rfl
    rw [mul_zero,add_zero] at h
    exact (mode_rate_le s p hk le_rfl ha hx' hm).trans (h.trans hCA)
  · exact le_trans (by nlinarith only [h₁]) h2A
  · have h := Real.sqrt_le_sqrt h₃
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Band.ratioK_pos s).le, Real.sqrt_sq hq.le] at h
    rw [abs_of_pos hq]
    exact h.trans (mul_le_mul_of_nonneg_right hYA hq.le)
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) hZA
    rw [le_div_iff₀ (Band.oddLow_pos s.exponent s.Rpos), mul_comm]
    exact h₄
  · rw [abs_of_pos hq]
    exact h₂.trans (mul_le_mul_of_nonneg_right ((Band.Khi_mono s hk.le hr 0).trans hKA) hq.le)

/-- The real frozen group on the unstable side. Only the individual
projection cost depends on the speed of the eigenmode. -/
theorem unstable_uniform (s : Scales q R ε) (p : Profile ε ν) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ {k a : ℝ} {x y : Space ν},
      0 < k → 0 < a → ⟪Band.e ν,x⟫ = 1 → Mode ν q k 0 a x y →
      Unstable (pairRotation _) k (diagonal s p k 0) (k * a)
        (growing x y) (modeTerminal x y) C (projectionCost A a) := by
  obtain ⟨A,hA,hline⟩ := mode_line_uniform s p
  obtain ⟨M,_,hM⟩ := diagonal_uniform s p
  let m := Band.d q / (2 + 4 * Band.ratioK q R)
  have hm : 0 < m := by
    have := Band.d_pos s.exponent
    have := Band.ratioK_pos s
    unfold m
    positivity
  let C := max (2 * A ^ 2) (max (speedCost A) (Real.sqrt (M / m) * (1 + 2 * A ^ 2)))
  have hsum : 2 * A ^ 2 ≤ C := le_max_left _ _
  have hspeed : speedCost A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcentre : Real.sqrt (M / m) * (1 + 2 * A ^ 2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hc : 0 ≤ C := le_trans (by positivity) hsum
  refine ⟨A,C,hA,hc,?_⟩
  intro k a x y hk ha hx hmode
  have hx' : x ≠ 0 := by intro hz; simp [hz] at hx
  have h := mode_eigenpair s p hk le_rfl ha hx' hmode
  have hw := hline hk ha hx hmode
  refine ⟨h,hk,mul_pos hk ha,hc,hw.cost_nonneg,hw.plus,hw.minus,
    fun X => (hw.sum X).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)),
    fun X => (hw.speed X).trans (mul_le_mul_of_nonneg_right hspeed (norm_nonneg _)),?_⟩
  intro u v hL r hr t ht X
  have hnorm := hM k 0 hk.le le_rfl
  rw [mul_zero, add_zero] at hnorm
  have hg : ‖centre (pairRotation _) (growing x y) (modeTerminal x y) X‖ ≤
      (1 + 2 * A ^ 2) * ‖X‖ := by
    rw [centre, sub_right_comm, ← sub_add_eq_sub_sub, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hw.sum X))
  refine (h.flow_centre (hL := hL) hr ht hm (mode_centre s p hk le_rfl ha hx hmode)
    hnorm X).trans ?_
  refine (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcentre (norm_nonneg _)

end GsqgSingular.Hyperplane
