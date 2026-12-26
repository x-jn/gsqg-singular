/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyFrame

@[expose] public section

/-!
# Frequency range seen by the exterior fields

These are the physical frequencies on the full initial interval. The
projection and the profile both use the value of that very same clock.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy.FrameData
open StripTimes (q q_pos log_losses)

variable {p : Tuning} {H lo hi l : ℝ}

def lam (d : FrameData p H lo hi l) := TimeChange.freq d.f d.T d.F.g

theorem lam_cont_full (d : FrameData p H lo hi l) : ContinuousOn d.lam (Icc 0 d.T) := by
  have h : ContinuousOn d.F.g (Icc 0 d.T) := HasDerivWithinAt.continuousOn d.F.dg
  exact continuousOn_const.div (h.pow 2)
    (fun _ ht => (pow_pos (d.F.positive _ ht) 2).ne')

theorem lam_cont (d : FrameData p H lo hi l) : ContinuousOn d.lam (Icc 0 d.S) :=
  d.lam_cont_full.mono (Icc_subset_Icc_right d.time.2)

theorem lam_range (d : FrameData p H lo hi l) (hs : ScaleReady p H hi l)
    (hl : 0 < l) (hlo : 0 < lo) (he : q l ≤ exp l)
    (t : ℝ) (ht : t ∈ Icc 0 d.T) :
    d.lam t ∈ Icc (lo/l^2) (exp ((2*H+1)*l)) := by
  have hT := d.F.positive _ (right_mem_Icc.mpr (ht.1.trans ht.2))
  have h := d.F.positive _ ht
  have h₁ := d.data.growth 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht
  rw [d.F.g_zero] at h₁
  have h₂ := d.data.growth t ht _ (right_mem_Icc.mpr ht.2)
  have hf := hlo.trans_le d.frequency.1
  rw [lam,TimeChange.freq,mem_Icc,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_iff₀ (by positivity)]

  constructor
  · exact (mul_le_mul d.frequency.1 (pow_le_pow_left₀ h.le h₂ 2)
      (sq_nonneg _) hf.le).trans_eq (by ring)
  have h₃ : d.f ≤ exp l * d.F.g t^2 := by
    calc
      _ ≤ d.f * (l*d.F.g t)^2 := le_mul_of_one_le_right hf.le (one_le_pow₀ h₁)
      _ = d.f*l^2*d.F.g t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hs.cost _ d.frequency.2).trans he) (sq_nonneg _)
  refine (mul_le_mul h₃ (pow_le_pow_left₀ hT.le d.data.size 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [show (2*H+1)*l = l+(H*l+H*l) by ring,exp_add,exp_add]
  ring

theorem frequencies_full (p : Tuning) (H hi : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ t ∈ Icc 0 d.T,
      d.lam t ∈ Icc (lo/l^2) (exp ((2*H+1)*l)) := by
  filter_upwards [scale_ready p H hi,eventually_gt_atTop 0,
    log_losses 0 1 0 zero_lt_one (show (1:ℝ)/2 < 1 by norm_num) zero_lt_one]
    with l hs hl h d t ht
  have he : q l ≤ exp l := by
    rw [← Real.log_le_log_iff (q_pos l) (exp_pos _), Real.log_exp]
    simpa only [zero_add,one_mul,zero_mul,add_zero,Real.rpow_one] using h
  exact d.lam_range hs hl hlo he _ ht

theorem frequencies (p : Tuning) (H hi : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ t ∈ Icc 0 d.S,
      d.lam t ∈ Icc (lo/l^2) (exp ((2*H+1)*l)) := by
  filter_upwards [frequencies_full p H hi hlo] with l h d t ht
  exact h d t (Icc_subset_Icc_right d.time.2 ht)

end GsqgSingular.EarlyEnergy.FrameData
