/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileTime

@[expose] public section

/-! # Speed at the physical sampling times -/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters)
open StripTimes (q exponent)

variable {a : Parameters} {b c C₀ τ : ℝ} {m i : ℕ}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X}

theorem Timed.speed_continuous (h : Timed a C₀ c τ b m i Y θ P F) (x : X) :
    ContinuousOn ((Y x).speed a.α i) (Icc (F.S x) (T b)) := by
  have hc := h.2.2.1.physical.speed
  have he : ClockContinuity.vel a.α (q (L b i)*H b i) (fun x => (Y x).F) =
      fun x => (Y x).speed a.α i := by
    rw [PacketBudget.q_scales,← H_succ]
    rfl
  rw [he] at hc
  have h₀ : ContinuousOn ((Y x).speed a.α i) (Icc 0 (T b)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hc.comp ((continuous_const (y := x)).prodMk continuous_id))
  exact h₀.mono (Icc_subset_Icc_left (F.endTime x).1)

theorem Timed.speed_bound (h : Timed a C₀ c τ b m i Y θ P F)
    (hb : 8 ≤ b) (hl : 1 ≤ L b i) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hc : 0 < c)
    (hf : F.f ∈ Icc a.lo a.hi) (x : X) (hy : (Y x).admissible c a.H τ i)
    (t : ℝ) (ht₀ : t ∈ Icc (F.S x) (T b)) :
    |(Y x).speed a.α i t| ≤ q (L b i) ^ (3:ℝ) := by
  have hf₀ := a.positive.trans_le hf.1
  have hg := (Y x).F.positive t (Icc_subset_Icc_left (F.endTime x).1 ht₀)
  have hT := (Y x).F.positive (T b) (right_mem_Icc.mpr (T_pos b).le)
  have hfreq := (phase_range hb hl ht ht' hc a.strain hy
    (show F.f ∈ Icc F.f F.f from ⟨le_rfl,le_rfl⟩) hf₀
    (h.1 x).2.2).2.2.2 t ht₀
  have hs : (Y x).F.g t ^ 2 ≤ (Y x).F.g (T b) ^ 2 :=
    (mul_le_mul_iff_right₀ hf₀).mp ((le_div_iff₀ (pow_pos hg 2)).mp hfreq.1)
  have hle : (Y x).F.g t ≤ (Y x).F.g (T b) := by
    by_contra! hv
    exact (not_lt.mpr hs) (pow_lt_pow_left₀ hv hT.le (by decide))
  have hpos := TimeChange.speed_pos (α := a.α) (H_pos b (i+1)) hT hg
  rw [Stage.speed,abs_of_pos hpos,PacketBudget.q_scales]
  refine (TimeChange.speed_lower (zero_lt_one.trans a.lower) a.upper hf₀
    (H_pos b (i+1)) hT hg hle).2.trans ?_
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact H_le_Q_cube b (i+1)

end GsqgSingular.MovingProfile
end
