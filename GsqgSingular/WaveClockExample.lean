/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WaveClock
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# A trace-free matrix for which the strip clock applies

This checks nonemptiness of the stretching and shear assumptions. The
matrix is an input to the one-strip clock. Realizing this input by a
solution of the original PDE is a separate question.
-/

noncomputable section
namespace GsqgSingular.TimeChange.Triangular

open Real Filter Set GsqgSingular.MovingFrame GsqgSingular.StripTimes

/-- A trace-free constant matrix with positive shear and longitudinal
strain l⁻³⁹. -/
def matrix (l : ℝ) : Mat :=
  ((l^39)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-(l^39)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem matrix_apply (l : ℝ) (p : Point) :
    matrix l p = ((l^39)⁻¹ * p.1 + p.2, -(l^39)⁻¹ * p.2) := rfl

theorem chi_matrix (l : ℝ) : chi (matrix l) (1,0) = (l^39)⁻¹ := by
  simp [chi,dot,matrix_apply]

theorem omega_matrix (l : ℝ) : omega (matrix l) (1,0) = 0 := by
  simp [omega,dot,J_apply,matrix_apply]

theorem shear_matrix (l : ℝ) : shear (matrix l) (1,0) = 1 := by
  simp [shear,dot,J_apply,matrix_apply,omega_matrix]

def frame (l : ℝ) : Frame (l^40) (fun _ => matrix l) where
  g t := exp ((l^39)⁻¹ * t)
  e _ := (1,0)
  g_zero := by simp
  e_zero := rfl
  positive _ _ := exp_pos _
  unit _ _ := by simp [dot]
  trace _ _ := by simp [traceless,matrix_apply]
  dg t _ := by
    rw [chi_matrix, mul_comm ((l^39)⁻¹) (exp _)]
    exact (hasDerivAt_const_mul (x := t) ((l^39)⁻¹)).exp.hasDerivWithinAt
  de t _ := by
    rw [omega_matrix, zero_smul]
    exact hasDerivWithinAt_const _ _ _

theorem terminal {l : ℝ} (hl : 0 < l) : (frame l).g (l^40) = exp l := by
  change exp ((l^39)⁻¹ * l^40) = exp l
  congr 1
  field_simp

theorem data {l : ℝ} (hl : 1 ≤ l) :
    Data (l^40) 1 1 1 1 l (nextScale l) (q l) (frame l) (fun _ => 1) := by
  have hp := zero_lt_one.trans_le hl
  refine ⟨le_rfl,?_,?_,by simp,?_,?_,?_⟩
  · simpa only [mul_one, pow_one] using
      pow_le_pow_right₀ (q_ge_one l) (show (1:ℕ) ≤ 3 by norm_num)
  · exact pow_le_pow_left₀ hp.le
      (Real.self_le_rpow_of_one_le hl (by norm_num : (1:ℝ) ≤ 5/4)) 40
  · rw [terminal hp,one_mul]
  · intro u _ t ht
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1
      (by positivity : 0 ≤ (l^39)⁻¹))).trans (le_mul_of_one_le_left (exp_pos _).le hl)
  · have hs (t : ℝ) : transverse (frame l) t = 1 := shear_matrix _
    have hc (t : ℝ) : longitudinal (frame l) t = (l^39)⁻¹ := chi_matrix _
    refine ⟨fun t _ => by simp [hc,one_div], fun t _ => by simp [hs],
      fun t _ => by rw [hs,sub_self,abs_zero]; positivity, ⟨0,?_⟩,?_⟩
    · intro x _ y _
      simp
    · exact Eventually.of_forall fun t _ =>
        ⟨0,by rw [abs_zero]; positivity, hasDerivWithinAt_const _ _ _⟩

variable {α A lo hi c₀ : ℝ}

/-- Actual application of the general clock to smooth exterior data,
uniformly on a compact positive frequency interval. -/
theorem clock_exists (ha : 0 < α) (ha' : α < 2) (hA : exponent α ≤ A)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi,
      let v := speed α (q l) (l^40) (frame l).g
      let S := FirstScale.duration c₀ f (nextScale l)
      ∃ a ∈ Ioo 0 (l^40),
        freq f (l^40) (frame l).g a = q l ^ A ∧
        (∀ u ∈ Icc 0 (l^40), freq f (l^40) (frame l).g u = q l ^ A → u = a) ∧
        (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) ∧
        Late a (l^40) α 1 l (q l) S f (frame l).g (fun _ => 1) (fun _ => 1) v A := by
  filter_upwards [eventually_ge_atTop 1, scalar_clock_at ha ha' zero_lt_one 1
    hlo hlh zero_lt_one hc₀ hA] with l hl h
  intro f hf
  have r := data hl
  have hder (t : ℝ) (ht : t ∈ Icc 0 (l^40)) : HasDerivWithinAt (frame l).g
      (longitudinal (frame l) t * (frame l).g t) (Icc 0 (l^40)) t := (frame l).dg t ht
  obtain ⟨a,ha₁,hjoin,hu,_,he,hlate,_⟩ :=
    h f hf _ _ _ _ _ _ r.scale r.height r.time r.window (frame l).positive hder r.growth r.h2
  have hs : transverse (frame l) = fun _ => 1 := funext fun _ => shear_matrix _
  simp only [mul_one,one_mul,div_one,sub_self,max_self,hs] at ha₁ hu he hlate
  exact ⟨a,ha₁,hjoin,hu,he,hlate⟩

end GsqgSingular.TimeChange.Triangular
