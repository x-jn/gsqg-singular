/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowClock
public import GsqgSingular.StretchClock

@[expose] public section

/-!
# The slope and time hypotheses follow from the established frame estimates

This applies on every physical subinterval of the first and later strips.
The physical clock in the later case is the one in the frame construction.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch TimeChange StretchClock
set_option maxRecDepth 4096

variable {a T S H K f l c₀ β Q c C K₀ κ u U m f₀ f₁ : ℝ}
  {M D A R : ℝ → Mat} {ν : ℝ → ℝ}

/-- The actual duration of the late interval in strip time. -/
theorem duration_bound (hl : 0 < l) (hc₀ : c₀ ≤ 1) (hf : 0 < f) (hk : 1 ≤ K*f) :
    FirstScale.duration c₀ f l ≤ K / (l⁻¹)^41 := by
  rw [FirstScale.duration,FirstScale.growth]
  calc
    _ = (c₀ / f)*l^41 := by field_simp
    _ ≤ K*l^41 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mpr (hc₀.trans hk))
      (by positivity)
    _ = _ := by rw [inv_pow,div_inv_eq_mul]

theorem late_clock (h : Ready a T (FirstScale.duration c₀ f l) H ν)
    (hv : ContinuousOn ν (Icc 0 T)) (hl : 1 ≤ l) (hc₀ : c₀ ≤ 1)
    (hf : 0 < f) (hk₀ : 1 ≤ K) (hk : 1 ≤ K*f) :
    LateClock (entry a T (FirstScale.duration c₀ f l) ν) T l⁻¹ f K (clock T ν) ν := by
  have ht := zero_lt_one.trans_le hl
  have hs := Icc_subset_Icc_left (b := T) h.entry_mem.1
  refine ⟨h.entry_mem.2,hk₀,inv_pos.mpr ht,inv_le_one_of_one_le₀ hl,hf,hk,?_,
    fun _ hr => (h.ext.pos _ (hs hr)).le,hv.mono hs,fun _ hr =>
      (h.ext.derivative _ (hs hr)).mono hs⟩
  intro r hr
  have hc := (h.after hr).1
  exact ⟨(neg_le_neg (duration_bound ht hc₀ hf hk)).trans hc.1,hc.2⟩

theorem early_centre {F : Frame T M} (G : Frame T (EarlyStretch.update F ν A R))
    (he : EarlyStretch.Early F ν A R β Q H a) :
    ∀ r ∈ Icc 0 a, ‖relative F G r-(1,0)‖ ≤ 1/2 := by
  have hq : 0 < Q := by linarith only [he.large]
  have hq' : Q⁻¹ ≤ 1/4 := (inv_le_iff_one_le_mul₀ hq).mpr (by linarith only [he.large])
  have hp := (pow_le_of_le_one (inv_nonneg.mpr hq.le) (hq'.trans (by norm_num))
    (by decide : (480:ℕ) ≠ 0)).trans hq'
  exact fun _ hr => (he.close G _ hr).trans (by linarith only [hp])

theorem late_centre {F : Frame T M} (G : Frame T (EarlyStretch.update F ν A R))
    (h : Ready a T S H ν)
    (hl : EarlyStretch.MainStrip F G (physical a T ν) (-S) c C K₀ κ u U m l f) :
    ∀ r ∈ Icc (entry a T S ν) T, 0 < (relative F G r).1 ∧
      -((l⁻¹)^350) ≤ (relative F G r).2/(relative F G r).1 := by
  intro r hr
  obtain ⟨hs,he⟩ := h.after hr
  have hp := Stretch.Late.positive hl _ hs
  have hf := Stretch.Late.floor hl _ hs
  rw [he] at hp hf
  exact ⟨hp,hf⟩

theorem first_clock (hl : 1 ≤ l) (hf : 0 < f) (hk₀ : 1 ≤ K) (hk : 1 ≤ K*f) :
    LateClock 0 (FirstStretch.time l) l⁻¹ f K (fun r => r-FirstStretch.time l)
      (fun _ => 1) := by
  have ht := zero_lt_one.trans_le hl
  have hu : FirstStretch.time l ≤ K/(l⁻¹)^41 := by
    rw [inv_pow,div_inv_eq_mul,FirstStretch.time]
    exact (pow_le_pow_right₀ hl (by decide : 40 ≤ 41)).trans
      (le_mul_of_one_le_left (by positivity) hk₀)
  refine ⟨by unfold FirstStretch.time; positivity,hk₀,inv_pos.mpr ht,
    inv_le_one_of_one_le₀ hl,hf,hk,?_,fun _ _ => zero_le_one,continuousOn_const,?_⟩
  · intro r hr
    exact ⟨by linarith only [hr.1,hu],sub_nonpos.mpr hr.2⟩
  · exact fun r _ => ((hasDerivAt_id' r).sub_const _).hasDerivWithinAt

theorem first_centre (G : Frame (FirstStretch.time l) D)
    (h : FirstStretch.Solved G c C K₀ κ f₀ f₁) :
    let F := FirstStretch.trivialFrame (FirstStretch.time l)
    (∀ r ∈ Icc (0:ℝ) 0, ‖relative F G r-(1,0)‖ ≤ 1/2) ∧
    (∀ r ∈ Icc 0 (FirstStretch.time l), 0 < (relative F G r).1 ∧
      -((l⁻¹)^350) ≤ (relative F G r).2/(relative F G r).1) := by
  intro F
  constructor
  · intro r hr
    rw [le_antisymm hr.2 hr.1]
    unfold F
    rw [FirstStretch.relative_first,G.g_zero,G.e_zero,one_smul,sub_self,norm_zero]
    norm_num
  · intro r hr
    have hs : r-FirstStretch.time l ∈ Icc (FirstStretch.start l) 0 :=
      ⟨by unfold FirstStretch.start; linarith only [hr.1],sub_nonpos.mpr hr.2⟩
    have hp := h.positive _ hs
    have hf := (h.slope _ hs).1
    rw [FirstStretch.x,sub_add_cancel] at hp
    rw [FirstStretch.y,FirstStretch.x,sub_add_cancel] at hf
    exact ⟨hp,hf⟩

end GsqgSingular.OldFlow
end
