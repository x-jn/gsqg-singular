/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileFrame

@[expose] public section

/-!
# Nonemptiness of the early frame hypotheses

For every exponent in the open interval we use a constant upper
triangular traceless matrix with unit shear. The joining time is
strictly inside the physical interval. This example tests the clock
input only and imposes no claim about realization by an outer strip.
-/

noncomputable section
open Set Filter Real

namespace GsqgSingular.EarlyProfile.Example
open MovingFrame (Mat Frame dot J chi omega shear)
open TimeChange (longitudinal transverse freq)
open StripTimes (nextScale q q_ge_one exponent)

def slope (l : ℝ) : ℝ := 1/l^39

def mat (l : ℝ) : Mat :=
  (slope l • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-slope l) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem mat_apply (l : ℝ) (x : Point) :
    mat l x = (slope l * x.1 + x.2,-slope l * x.2) := rfl

theorem mat_chi (l : ℝ) : chi (mat l) (1,0) = slope l := by
  simp [chi,dot,mat_apply]

theorem mat_omega (l : ℝ) : omega (mat l) (1,0) = 0 := by
  simp [omega,dot,mat_apply,MovingFrame.J_apply]

theorem mat_shear (l : ℝ) : shear (mat l) (1,0) = 1 := by
  simp [shear,dot,mat_apply,mat_omega,MovingFrame.J_apply]

def frame (l : ℝ) : Frame (l^40) (fun _ => mat l) where
  g t := exp (slope l * t)
  e _ := (1,0)
  g_zero := by simp
  e_zero := rfl
  positive := fun _ _ => exp_pos _
  unit := by simp [dot]
  trace := by simp [MovingFrame.traceless,mat_apply]
  dg := by
    intro r _
    simpa only [mat_chi,id_eq,mul_one,one_mul,mul_comm] using!
      (((hasDerivAt_id r).const_mul (slope l)).exp.hasDerivWithinAt
        (s := Icc 0 (l^40)))
  de := by
    intro r _
    rw [mat_omega,zero_smul]
    exact hasDerivWithinAt_const _ _ _

theorem box {l : ℝ} (hl : 1 ≤ l) : FirstStretch.Box (mat l) (1*1) := by
  have hs : 0 ≤ slope l := div_nonneg zero_le_one (by positivity)
  have hu : slope l ≤ 1 := (div_le_one (by positivity : 0 < l^39)).mpr (one_le_pow₀ hl)
  constructor <;> simp [Stretch.entries,mat_apply,abs_of_nonneg hs,hu]

theorem frame_data {l : ℝ} (hl : 1 ≤ l) :
    TimeChange.Data (l^40) 1 1 1 1 l (nextScale l) (q l) (frame l) (fun _ => 1) := by
  have hp := zero_lt_one.trans_le hl
  have hs : 0 < slope l := by unfold slope; positivity
  refine ⟨le_rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_one]
    exact le_self_pow₀ (q_ge_one _) (by decide)
  · exact pow_le_pow_left₀ hp.le (Real.self_le_rpow_of_one_le hl (by norm_num)) _
  · simp
  · change exp (slope l * l^40) ≤ exp (1*l)
    unfold slope
    apply le_of_eq
    congr 1
    field_simp
  · intro u _ t ht
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hs.le)).trans
      (le_mul_of_one_le_left (exp_pos _).le hl)
  refine ⟨?_,?_,?_,⟨0,?_⟩,?_⟩
  · intro t _
    change chi (mat l) (1,0) ∈ _
    simp [mat_chi,slope]
  · intro t _
    change shear (mat l) (1,0) ∈ _
    simp [mat_shear]
  · intro t _
    change |shear (mat l) (1,0) - 1| ≤ _
    rw [mat_shear,sub_self,abs_zero]
    positivity
  · exact (LipschitzWith.const _).lipschitzOnWith
  filter_upwards with t _
  exact ⟨0,by rw [abs_zero]; positivity,hasDerivWithinAt_const _ _ _⟩

theorem crossing {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    ∀ᶠ l : ℝ in atTop, ∃ S ∈ Ioo 0 (l^40), TimeChange.freq 1 (l^40) (frame l).g S = q l ^ StripTimes.exponent α := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    TimeChange.st_t (zero_lt_one.trans ha) hb zero_lt_one le_rfl
      zero_lt_one le_rfl zero_lt_one zero_lt_one] with l hl h
  obtain ⟨S,hS,hjoin,_⟩ := (h 1 (by simp) (l^40) 1 (frame l) _ (frame_data hl)).joining
  exact ⟨S,by simpa using hS,hjoin⟩

end GsqgSingular.EarlyProfile.Example
