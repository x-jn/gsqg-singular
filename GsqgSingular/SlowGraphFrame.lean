/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphClock
public import GsqgSingular.SlowGraphScales
public import GsqgSingular.TimeChange
public import GsqgSingular.FirstStretch

@[expose] public section

/-!
# Actual coefficients of a slowly evolving strip

The scale, time speed and transverse shear come from one moving frame.
The bounds on the whole physical interval only use the growth and entry
bounds from the strip assumptions.
-/

noncomputable section
open Set Real
namespace GsqgSingular.SlowGraph
open Causal StripTimes TimeChange MovingFrame

structure Strip (T H l : ℝ) where
  P : ℝ
  f : ℝ
  M : ℝ → Mat
  F : Frame T M
  continuous : ContinuousOn M (Icc 0 T)
  box : ∀ t ∈ Icc 0 T, FirstStretch.Box (M t) (H*P)
  time : 0 < T
  length : T ≤ nextScale l ^ 40
  scale : 1 ≤ P
  height : q l * P ≤ q l ^ 3
  growth : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, F.g s ≤ l * F.g t
  size : F.g T ≤ exp (H*l)
  positive : 0 < f

namespace Strip

variable {T H l α lo hi : ℝ}

def ofData {P c τ f : ℝ} {M : ℝ → Mat} {F : Frame T M} {b : ℝ → ℝ}
    (hD : TimeChange.Data T P c H τ l (nextScale l) (q l) F b)
    (hM : ContinuousOn M (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, FirstStretch.Box (M t) (H*P)) (hT : 0 < T) (hf : 0 < f) :
    Strip T H l :=
  ⟨P,f,M,F,hM,hB,hT,hD.time,hD.scale,hD.height,hD.growth,hD.size,hf⟩

variable (S : Strip T H l)

theorem final_pos : 0 < S.F.g T :=
  S.F.positive _ (right_mem_Icc.mpr S.time.le)

def frequency : Scalar T where
  toFun t := TimeChange.freq S.f T S.F.g t
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (TimeChange.freq S.f T S.F.g) (Icc 0 T) from fun _ ht =>
      (freq_derivative (χ := longitudinal S.F) _ _ (S.F.positive _ ht) (S.F.dg _ ht)
        ).continuousWithinAt)

theorem frequency_pos (t : Time T) : 0 < S.frequency t :=
  TimeChange.freq_pos S.positive S.final_pos (S.F.positive _ t.property)

theorem comparison (s t : Time T) (hst : s ≤ t) :
    S.frequency t ≤ l^2 * S.frequency s :=
  freq_compare S.positive S.final_pos (S.F.positive _ s.property)
    (S.F.positive _ t.property) (S.growth _ s.property _ ⟨hst,t.property.2⟩)

def clock (α A : ℝ) (hl : 1 ≤ l) : Clock T where
  time := S.time
  scale := S.frequency
  pos := S.frequency_pos
  distortion := l^2
  one_le := one_le_pow₀ hl
  compare := S.comparison
  unit := unitScale α A l
  unit_pos := SlowGraph.unit_pos _ _ _

theorem frequency_lower (hl : 1 ≤ l) (hlo : lo ≤ S.f) (t : Time T) :
    lo/l^2 ≤ S.frequency t := by
  have hp := zero_lt_one.trans_le hl
  rw [div_le_iff₀' (by positivity)]
  refine hlo.trans ?_
  have h := S.comparison t ⟨T,right_mem_Icc.mpr S.time.le⟩ t.property.2
  change TimeChange.freq S.f T S.F.g T ≤ _ at h
  rwa [freq_final S.f S.final_pos] at h

theorem frequency_upper (hhi : S.f ≤ hi) (hh : hi*l^2 ≤ exp l) (t : Time T) :
    S.frequency t ≤ exp ((2*H+1)*l) := by
  have h₁ := S.growth 0 (left_mem_Icc.mpr S.time.le) _ t.property
  rw [S.F.g_zero] at h₁
  have hp := S.F.positive _ t.property
  have hf := S.positive
  have hu : S.f*l^2 ≤ exp l :=
    (mul_le_mul_of_nonneg_right hhi (sq_nonneg _)).trans hh
  calc
    _ ≤ S.f * S.F.g T ^ 2 * l^2 := by
      change TimeChange.freq S.f T S.F.g t ≤ _
      rw [TimeChange.freq, div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h₁ 2)
        (show 0 ≤ S.f * S.F.g T ^ 2 by positivity)
      linarith only [h]
    _ = S.F.g T ^ 2 * (S.f*l^2) := by ring
    _ ≤ exp (H*l)^2 * exp l := mul_le_mul
      (pow_le_pow_left₀ S.final_pos.le S.size 2) hu (by positivity) (by positivity)
    _ = exp ((2*H+1)*l) := by
      rw [sq, ← exp_add, ← exp_add]
      congr 1
      ring

def speedPath (α : ℝ) : Scalar T where
  toFun t := speed α (q l*S.P) T S.F.g t
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (speed α (q l*S.P) T S.F.g) (Icc 0 T) from fun _ ht =>
      (speed_derivative (χ := longitudinal S.F) _ _ S.final_pos (S.F.positive _ ht)
        (S.F.dg _ ht)).continuousWithinAt)

theorem speedPath_pos (α : ℝ) (t : Time T) : 0 < S.speedPath α t :=
  speed_pos _ (mul_pos (q_pos l) (zero_lt_one.trans_le S.scale))
    S.final_pos (S.F.positive _ t.property)

theorem speedPath_bound (ha : 0 < α) (hu : α < 2) (hl : 1 ≤ l) (hd : l^2 ≤ q l) :
    ‖S.speedPath α‖ ≤ q l ^ 4 := by
  have hq := q_pos l
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [Real.norm_of_nonneg (S.speedPath_pos _ t).le]
  have h₁ := (div_le_iff₀ S.final_pos).mpr
    (S.growth _ t.property T (right_mem_Icc.mpr t.property.2))
  have h₂ := div_pos (S.F.positive _ t.property) S.final_pos
  have h₃ : (S.F.g t / S.F.g T) ^ α ≤ q l := by
    refine (Real.rpow_le_rpow h₂.le h₁ ha.le).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hl hu.le).trans
      ((Real.rpow_two l).le.trans hd)
  rw [show q l ^ 4 = q l ^ 3 * q l by ring]
  exact mul_le_mul S.height h₃ (Real.rpow_nonneg h₂.le _) (by positivity)

def shearPath : Scalar T where
  toFun t := transverse S.F t
  continuous_toFun := by
    have hm : Continuous (fun t : Time T => S.M t) :=
      continuousOn_iff_continuous_domRestrict.mp S.continuous
    have he : Continuous (fun t : Time T => S.F.e t) :=
      continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn S.F.e (Icc 0 T)
        from fun t ht => (S.F.de t ht).continuousWithinAt)
    have hj := J.continuous.comp he
    exact (FrameExistence.dot_continuous he (hm.clm_apply hj)).add
      (FrameExistence.dot_continuous hj (hm.clm_apply he))

theorem shearPath_bound (h : 4*H ≤ q l) : ‖S.shearPath‖ ≤ q l ^ 3 := by
  have hq := q_pos l
  have hp := zero_lt_one.trans_le S.scale
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [Real.norm_eq_abs]
  have hm := S.box _ t.property
  have hb : |S.shearPath t| ≤ 4*(H*S.P) :=
    Stretch.shear_bound (S.M t) (S.F.unit _ t.property) hm.a hm.b hm.c hm.d
  linarith only [hb,mul_le_mul_of_nonneg_right h hp.le,S.height]

end Strip
end GsqgSingular.SlowGraph
