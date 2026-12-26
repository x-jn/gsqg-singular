/- The scalar transport estimate adapts HyperplaneBound, based on
   Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Forced.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   This version uses the complex absolute value. -/
module

public import GsqgSingular.HyperplaneHermitian

@[expose] public section

/-! # Transport of a complex terminal constraint -/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t s : ℝ} {Y F : ℝ → E} (J I : Rotation E)

theorem hBracket_integrable (hY : ContinuousOn Y (uIcc a t))
    (hF : IntervalIntegrable F volume a t) :
    IntervalIntegrable (fun r => hBracket J I (Y r) (F r)) volume a t := by
  have he : (fun r => hBracket J I (Y r) (F r)) =
      fun r => Complex.ofRealCLM (bracket J (I.op (Y r)) (F r)) -
        Complex.I • Complex.ofRealCLM (bracket J (Y r) (F r)) := by
    funext r
    apply Complex.ext <;> simp [hBracket]
  rw [he]
  exact (integrable_map_time Complex.ofRealCLM
    (bracket_integrable J (I.op.continuous.comp_continuousOn hY) hF)).sub
    ((integrable_map_time Complex.ofRealCLM (bracket_integrable J hY hF)).smul Complex.I)

def hTarget (Y F : ℝ → E) (t : ℝ) (z : ℂ) (s : ℝ) :=
  z - ∫ u in s..t, hBracket J I (Y u) (F u)

/-- The size of the data in parentheses in `ev:bound`. -/
def hData (a t : ℝ) (y : E) (z : ℂ) (F : ℝ → E) :=
  ‖z‖ / ‖y‖ + ∫ u in a..t, ‖F u‖

omit [InnerProductSpace ℝ E] in
theorem hData_nonneg (hat : a ≤ t) (y : E) (z : ℂ) (F : ℝ → E) :
    0 ≤ hData a t y z F :=
  add_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (intervalIntegral.integral_nonneg_of_forall hat (fun _ => norm_nonneg _))

theorem hTarget_bound {P : ℝ} (hP : 0 ≤ P)
    (hY : ContinuousOn Y (uIcc a t)) (hne : ∀ r ∈ Icc a t, Y r ≠ 0)
    (hprop : ∀ r ∈ Icc a t, ∀ v ∈ Icc a t, r ≤ v → ‖Y v‖ ≤ P * ‖Y r‖)
    (hF : IntervalIntegrable F volume a t) (z : ℂ) (hs : s ∈ Icc a t) :
    ‖hTarget J I Y F t z s‖ / ‖Y s‖ ≤ P * hData a t (Y t) z F := by
  have ht := right_mem_Icc.mpr (hs.1.trans hs.2)
  have hn := norm_pos_iff.mpr (hne _ hs)
  have hnt := norm_pos_iff.mpr (hne _ ht)
  have hsub := uIcc_subset_uIcc_right (Icc_subset_uIcc hs)
  have hi := (hBracket_integrable J I hY hF).mono_set hsub
  have hf := (hF.norm.mono_set hsub).const_mul (P * ‖Y s‖)
  have hInt : ‖∫ v in s..t, hBracket J I (Y v) (F v)‖ ≤
      P * ‖Y s‖ * ∫ v in a..t, ‖F v‖ := by
    have hcomp := intervalIntegral.integral_mono_on hs.2 hi.norm hf
      (fun v hv => by
        exact (hBracket_bound J I _ _).trans
          (mul_le_mul_of_nonneg_right (hprop s hs v ⟨hs.1.trans hv.1, hv.2⟩ hv.1)
            (norm_nonneg _)))
    rw [intervalIntegral.integral_const_mul] at hcomp
    exact (intervalIntegral.norm_integral_le_integral_norm hs.2).trans
      (hcomp.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
        hs.1 hs.2 le_rfl (.of_forall fun _ => norm_nonneg _) hF.norm) (by positivity)))
  have hz := mul_le_mul_of_nonneg_left (hprop s hs t ht hs.2)
    (show 0 ≤ ‖z‖ / ‖Y t‖ by positivity)
  rw [div_mul_cancel₀ _ hnt.ne'] at hz
  unfold hTarget hData
  apply (div_le_iff₀ hn).mpr
  refine (norm_sub_le _ _).trans ?_
  linarith only [hz, hInt]

end GsqgSingular.Hyperplane
