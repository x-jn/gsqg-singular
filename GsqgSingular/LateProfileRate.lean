/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphRate
public import GsqgSingular.MovingProfileFootprint
public import GsqgSingular.LateProfileCost
public import GsqgSingular.LateProfileClassical

@[expose] public section

/-!
# Slow background cost in the fast clock

The late lower bound follows from the joining frequency and the
one-sided growth control of the frame. It permits division by the
clock rate on the entire late interval, including the terminal time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter
namespace GsqgSingular.LateProfile
open EarlyEnergy SlowGraph StripTimes
open GraphLevel (Event unique_bands)
open GraphLevel.Estimates (Bounded domain)

variable {e H B lo hi l R t a C ν : ℝ} {n m : ℕ} {p : Tuning}

def clockSpeed (d : FrameData p H lo hi l) : ℝ → ℝ :=
  TimeChange.speed p.α (q l*d.P) d.T d.F.g

theorem clock_lower (d : FrameData p H lo hi l) (hlo : 0 < lo)
    (hr : lo⁻¹ * l^2 ≤ q l) (ht : t ∈ Icc d.S d.T) :
    (q l ^ exponent p.α)⁻¹ ≤ clockSpeed d t := by
  have hT := d.F.positive _ (right_mem_Icc.mpr (d.time.1.trans d.time.2))
  have hS := d.F.positive _ d.time
  have hg := d.F.positive t (Icc_subset_Icc_left d.time.1 ht)
  have hf := hlo.trans_le d.frequency.1
  have hq := q_pos l
  have hP := d.data.scale
  have hN : 1 ≤ q l * d.P := one_le_mul_of_one_le_of_one_le (q_ge_one l) hP
  have hα := zero_lt_one.trans p.lower
  rcases le_total (d.F.g t) (d.F.g d.T) with h | h
  · have hfreq := TimeChange.freq_compare hf hT hS hg (d.data.growth _ d.time t ht)
    rw [d.join] at hfreq
    have hleft : l^2 ≤ q l * d.f :=
      ((inv_mul_le_iff₀ hlo).mp hr).trans ((mul_comm lo _).trans_le
        (mul_le_mul_of_nonneg_left d.frequency.1 hq.le))
    have hpos := Real.rpow_pos_of_pos hq (exponent p.α)
    refine le_trans ?_ (TimeChange.speed_lower hα p.upper hf
      (zero_lt_one.trans_le hN) hT hg h).1
    rw [← mul_div_assoc,le_div_iff₀ (TimeChange.freq_pos hf hT hg),inv_mul_le_iff₀ hpos]
    refine hfreq.trans ?_
    rw [mul_comm (l^2)]
    exact mul_le_mul_of_nonneg_left (hleft.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le hP) hf.le)) hpos.le
  · have h₁ : 1 ≤ q l ^ exponent p.α := Real.one_le_rpow (q_ge_one _) (by
      unfold exponent
      positivity)
    exact (inv_le_one_of_one_le₀ h₁).trans
      (one_le_mul_of_one_le_of_one_le hN (Real.one_le_rpow ((one_le_div hT).mpr h) hα.le))

/-- Derivative at frozen horizontal phase, in the actual moving clock. -/
theorem frozen_phase {Z : Event → ℝ} {T s : ℝ} {v : ℝ → ℝ}
    (h : TimeChange.Change a T v) (hs : s ∈ TimeChange.span a T v)
    (hZ : ContDiffOn ℝ 1 Z (GraphLevel.shape (Icc a T) (GraphLevel.bands e)))
    (z : Point) (hz : z ∈ domain e) (L : ℝ) :
    let t := TimeChange.physical a T v s
    HasDerivWithinAt (fun u => Z ((TimeChange.physical a T v u,L*z.1),z.2))
      (((v t)⁻¹ • graphDot e (Icc a T) Z t L) z) (TimeChange.span a T v) s := by
  intro t
  have hg := Lattice.scalar_graph_time hZ (h.back hs) hz L
  rw [Pi.smul_apply,smul_eq_mul,mul_comm (v t)⁻¹,← div_eq_mul_inv]
  exact h.pull hs hg

theorem normalized_rate (he : 0 < e) (hv : 0 < ν) {f g : Field}
    (hg : Bounded (domain e) n (ν * PacketBudget.start l) g)
    (hf : Bounded (domain e) n (ν * (C * PacketBudget.start l)) (f - g)) :
    Bounded (domain e) n ((C+1)*PacketBudget.start l) (ν⁻¹ • f) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h := scale_bound hu (Primitive.add_bound hu hf hg) (inv_pos.mpr hv).le
  rw [sub_add_cancel,← mul_add,inv_mul_cancel_left₀ hv.ne',← add_one_mul] at h
  exact h

theorem full_clock_rate (p : Tuning) (P : Profile p.α e m) (hlo : 0 < lo) :
    ∀ᶠ l in atTop, ∀ {R k} (h : SlowGraph.Prepared P p.C H B lo hi R k l)
      (d : FrameData p H lo hi l) (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
      (hX : ContinuousOn X (Icc 0 d.T)), d.S < d.T → 0 ≤ R → m ≤ k →
      ∀ n, n+1 ≤ m → ∀ t ∈ Icc d.S d.T, ∀ (Z : Event → ℝ) (C : ℝ),
        let D := fun u => graphDot e (Icc d.S d.T) u t (d.lam t)
        Bounded (domain e) n (clockSpeed d t * (C*PacketBudget.start l))
          (D Z - D (h.sheet d ht hX)) →
        Bounded (domain e) n ((C+1)*PacketBudget.start l)
          ((clockSpeed d t)⁻¹ • D Z) := by
  filter_upwards [SlowGraph.Prepared.window_dot_small (H := H) (B := B) (lo := lo) (hi := hi)
    p P (exponent p.α), FrameData.scale_ready p H lo⁻¹,
    MovingProfile.perturbation_small P.lower P.upper] with l hrate hr hsmall
  intro R k h d ht X hX hS hR hk n hn t ht' Z C D hz
  have hc := clock_lower d hlo (hr.cost _ le_rfl) ht'
  have hv := (inv_pos.mpr (Real.rpow_pos_of_pos (q_pos l) (exponent p.α))).trans_le hc
  refine normalized_rate P.positive hv ((hrate h d ht hX hS hR hk n hn t ht').enlarge ?_) hz
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul hc hsmall (sq_nonneg _) hv.le

end GsqgSingular.LateProfile
