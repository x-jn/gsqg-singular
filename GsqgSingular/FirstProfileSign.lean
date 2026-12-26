/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileShape
public import GsqgSingular.BandSmoothDefs
public import GsqgSingular.RieszMode

@[expose] public section

/-!
# Positivity on the paired transition bands

The sign follows from the normalized real part on the upper band and
the reflected conjugate on the lower band. A strict comparison of the
loss at two frequencies proves strict positivity of the plane mode.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel
open scoped Real ContDiff ComplexConjugate

variable {e q f hi κ μ : ℝ} {I : Set ℝ} {p φ : ℝ → ℝ} {Z : Event → ℝ} {u : ℝ → ℂ}

theorem reflect_minus {y : ℝ} (hy : y ∈ minus e) : -y ∈ plus e := by
  obtain ⟨a,b⟩ := show -1-e ≤ y ∧ y ≤ -1+e from hy
  exact ⟨by linarith,by linarith⟩

theorem minus_nonpos (A : Admissible e I p Z) (hn : Normalized e p)
    {y : ℝ} (hy : y ∈ minus e) : p y ≤ 0 := by
  have hh := hn.upper _ (reflect_minus hy)
  rwa [A.odd,neg_nonneg] at hh

theorem abs_mass (A : Admissible e I p Z) (hn : Normalized e p) :
    (∫ y, |p y|) = 2 := by
  have h : (fun y => |p y|) = fun y => 2 * (plus e).indicator p y - p y := by
    funext y
    by_cases hy : y ∈ plus e
    · rw [indicator_of_mem hy,abs_of_nonneg (hn.upper y hy)]
      ring
    rw [indicator_of_notMem hy,two_mul,zero_add,zero_sub]
    by_cases hz : y ∈ minus e
    · exact abs_of_nonpos (minus_nonpos A hn hz)
    · simp [A.support_bands (show y ∉ bands e from fun h => h.elim hy hz)]
  have hm : MeasurableSet (plus e) := measurableSet_Icc
  rw [h,integral_sub ((A.integrable.indicator hm).const_mul _) A.integrable,
    integral_const_mul,integral_indicator hm,hn.mass,A.zero]
  norm_num

theorem pair_mass (A : Admissible e I p Z) (hn : Normalized e p)
    {F : ℝ → ℝ} (hF : Integrable F) {c C : ℝ}
    (h : ∀ y, c * |p y| ≤ F y ∧ F y ≤ C * |p y|) :
    c * 2 ≤ ∫ y, F y ∧ (∫ y, F y) ≤ C * 2 := by
  have h₁ := integral_mono (A.integrable.abs.const_mul c) hF (fun y => (h y).1)
  have h₂ := integral_mono hF (A.integrable.abs.const_mul C) (fun y => (h y).2)
  rw [integral_const_mul,abs_mass A hn] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem signed_amplitude (A : Admissible e I p Z) (hn : Normalized e p)
    (h : Band.SmoothWave e φ q f μ u) (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re)
    {y : ℝ} (hy : y ∈ bands e) :
    ‖u y‖ ≤ 1 ∧ κ * |p y| ≤ p y * (u y).re ∧ p y * (u y).re ≤ |p y| := by
  have hy' : y ∈ Horizontal.VerticalJet.domain e := hy.elim Or.inr Or.inl
  have hu := h.upper y hy'
  refine ⟨hu,?_,(le_abs_self _).trans ?_⟩
  · rcases hy with hy | hy
    · rw [abs_of_nonneg (hn.upper y hy),mul_comm κ]
      exact mul_le_mul_of_nonneg_left (hr y hy) (hn.upper y hy)
    · have h₁ := hr (-y) (reflect_minus hy)
      rw [h.symmetry _ hy',Complex.neg_re,Complex.conj_re] at h₁
      have h₂ := minus_nonpos A hn hy
      rw [abs_of_nonpos h₂]
      linarith only [mul_le_mul_of_nonpos_left h₁ h₂]
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hu)

theorem plane_bounds (hq : q ∈ Ioo (0:ℝ) 1) (hf : 0 ≤ f) (hh : f ≤ hi)
    {y : ℝ} (hy : 9/10 ≤ |y|) (hy' : |y| ≤ 11/10) :
    Band.G q hi (11/10) ≤ Band.G q f |y| ∧
    Band.G q f |y| ≤ Band.base q (9/10) := by
  have hp : 0 < |y| := by linarith
  refine ⟨?_,(Band.G_le_base hq f hp).trans (Band.base_anti hq (by norm_num) hy)⟩
  refine (Band.G_anti hq hi hp hy').trans ?_
  simp only [Band.G,ite_eq_right hp.ne']
  exact sub_le_sub_left (Band.L_mono hq hf hh _) _

theorem plane_pos (hq : q ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ hi) : 0 < Band.G q hi (11/10) := by
  have hm := Band.L_strict hq hh (show hi < hi+1 by linarith) (11/10)
  have hn := Band.G_nonneg hq (hi+1) (show (0:ℝ) < 11/10 by norm_num)
  simp only [Band.G,ite_eq_right (show (11:ℝ)/10 ≠ 0 by norm_num)] at hn ⊢
  exact hn.trans_lt (sub_lt_sub_left hm _)

theorem base_pos (hq : q ∈ Ioo (0:ℝ) 1) : 0 < Band.base q (9/10) := by
  rw [Band.base_eq (by norm_num : (0:ℝ) < 9/10)]
  exact div_pos (Band.d_pos hq) (by positivity)

end GsqgSingular.FirstProfile
