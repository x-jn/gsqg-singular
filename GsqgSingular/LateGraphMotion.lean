/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphStretch
public import GsqgSingular.HyperplaneClock
public import GsqgSingular.PropagatorJetScale
public import GsqgSingular.WeightedStepEnergy

@[expose] public section

/-!
# The weights from a physical evolution

This specialization selects the exponent b for energy and c for the
jets. All growth, radius and allowance parameters are fixed by L,
the terminal frequency and the prescribed exterior motion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000
open Set
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Hyperplane Propagator
open FirstScale (duration growth)

structure Motion (L E : ℝ) where
  s : ℝ
  c₀ : ℝ
  f : ℝ
  lam : ℝ → ℝ
  B : ℝ → ℝ
  large : 1 ≤ L
  rate : c₀ ∈ Ioc (0:ℝ) 1
  freq : 0 < f
  law : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B

namespace Motion
variable {L E : ℝ} (A : Motion L E) (α : ℝ) (b c : ℕ)

include A in
theorem positive : 0 < L := zero_lt_one.trans_le A.large
theorem time_pos : 0 < duration A.c₀ A.f L := (scale_duration A.freq A.large A.rate).1
theorem start : -(scaleQ L ^ 2) ≤ A.s := by
  linarith only [(neg_le_abs A.s).trans A.law.length]

theorem early : A.s < -duration A.c₀ A.f L := by
  linarith only [A.law.start,A.time_pos]

theorem negative : A.s < 0 := A.early.trans (neg_lt_zero.mpr A.time_pos)
theorem growth_pos : 0 < growth A.f L := div_pos A.freq (pow_pos A.positive _)

def clock : Moving where
  a := A.s
  Q := scaleQ L
  S := duration A.c₀ A.f L
  f := A.f
  L := L
  Γ := scaleQ L ^ b
  B := scaleQ L ^ c
  η := jetRatio α L
  D := scaleQ L ^ WeightedStep.earlyExp E b
  r₀ := 1/L^78
  h := growth A.f L
  start := A.start
  early := A.early.le
  Qpos := scaleQ_pos L
  Spos := A.time_pos
  fpos := A.freq
  large := A.large
  energy := one_le_pow₀ (scaleQ_ge_one L)
  jet := one_le_pow₀ (scaleQ_ge_one L)
  step := jetRatio_bounds A.large α
  source := one_le_pow₀ (scaleQ_ge_one L)
  rpos := div_pos zero_lt_one (pow_pos A.positive _)
  growth := A.growth_pos.le

theorem growth_duration : (A.clock α b c).h * (A.clock α b c).S = A.c₀ * L := by
  change growth A.f L * (A.c₀ * L / growth A.f L) = _
  rw [mul_div_cancel₀ _ A.growth_pos.ne']

def schedule := clockSchedule A.law (scaleQ_pos L)

def shearPath : C(Icc A.s 0,ℝ) :=
  ⟨fun t => A.B t,continuousOn_iff_continuous_domRestrict.mp A.schedule.cont_shear⟩

def scalePath : C(Icc A.s 0,ℝ) :=
  ⟨fun t => A.lam t,continuousOn_iff_continuous_domRestrict.mp A.schedule.cont_lam⟩

theorem upper (t : Icc A.s (0:ℝ)) : A.lam t + A.B t ≤ (scaleQ L)^⌈E⌉₊ :=
  clock_bound A.law (scaleQ_ge_one L) A.time_pos.le t t.property

theorem lower (t : Icc A.s (0:ℝ)) : A.f ≤ A.lam t := by
  rw [← A.law.final]
  exact A.law.monotone.1 t.property (right_mem_Icc.mpr A.negative.le) t.property.2

theorem shear_bound : ‖A.shearPath‖ ≤ (scaleQ L)^⌈E⌉₊ := by
  refine (ContinuousMap.norm_le _ (pow_nonneg (scaleQ_pos L).le _)).mpr fun t => ?_
  change ‖A.B t‖ ≤ _
  rw [Real.norm_of_nonneg (A.law.pos t t.property).2.le]
  exact (le_add_of_nonneg_left (A.law.pos t t.property).1.le).trans (A.upper t)

def stretch : Moving.Stretch (A.clock α b c) where
  lam := A.scalePath
  maxScale := (scaleQ L)^⌈E⌉₊ + A.f⁻¹
  large := (one_le_pow₀ (scaleQ_ge_one _)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr A.freq.le))
  pos := fun t => (A.law.pos t t.property).1
  upper t := (le_add_of_nonneg_right (A.law.pos t t.property).2.le).trans
    ((A.upper t).trans (le_add_of_nonneg_right (inv_nonneg.mpr A.freq.le)))
  lower t := by
    change 1 ≤ _ * A.lam t
    have hh : 1 ≤ A.f⁻¹ * A.lam t := by
      rw [inv_mul_eq_div,one_le_div A.freq]
      exact A.lower t
    exact hh.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (pow_nonneg (scaleQ_pos L).le _)) (A.law.pos t t.property).1.le)

theorem stretch_bound (h : A.f⁻¹ ≤ scaleQ L) :
    (A.stretch α b c).maxScale ≤ 2 * (scaleQ L)^⌈E⌉₊ := by
  have h₀ : 1 ≤ ⌈E⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith only [A.law.exponent_ge])).ne'
  rw [two_mul]
  exact add_le_add le_rfl (h.trans
    (le_self_pow₀ (scaleQ_ge_one L) (Nat.ne_of_gt h₀)))

end Motion
end GsqgSingular.LateGraph
