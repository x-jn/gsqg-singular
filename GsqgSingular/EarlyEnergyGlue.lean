/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergy
public import GsqgSingular.BareGlueClock
public import GsqgSingular.BareGlueFrame
public import GsqgSingular.MovingProfileJets

@[expose] public section

/-!
# Early profiles on the closed gluing intervals

The solution, the compact correction and the slow background are
tracked with concrete rates before taking any shifted restriction.
The compact correction has a common physical support and uniform
Fréchet derivative bounds on each slice.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy.Stream
open BareGlue (Track Confined PlaneBound)
open StripTimes (q width)
open UniformDecay (time)
open GlobalEnergy (shifted)

variable {p : Tuning} {s : Stream} {l S t τ T A R : ℝ} {g : Field}
  {W : Path} {i j : ℕ}

theorem Solution.track (h : s.Solution p l S g W) :
    Track S p.m W (s.dt p l W) :=
  ⟨h.profile,h.derivative,h.transport⟩

theorem Solution.track_diff (h : s.Solution p l S g W) :
    Track S p.m (W-s.Wb) (s.src p l W) :=
  ⟨h.spatial,h.src,h.difference⟩

theorem Solution.track_slow (h : s.Solution p l S g W) :
    Track S p.m s.Wb (s.dt p l W - s.src p l W) := by
  have he := h.track.sub h.track_diff
  rwa [sub_sub_cancel] at he

theorem Solution.track_on (h : s.Solution p l S g W)
    (hτ : 0 ≤ τ) (hs : T+τ ≤ S) (hT : 0 < T) :
    Track T 6 (shifted τ W) (time T (shifted τ W)) :=
  (((h.track.lower p.order).slide hτ hs).with_time hT)

theorem Solution.rate_on (h : s.Solution p l S g W)
    (hτ : 0 ≤ τ) (hs : T+τ ≤ S) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    time T (shifted τ W) t = s.dt p l W (t+τ) :=
  (h.track.slide hτ hs).actual hT ht

theorem EarlyBounds.confined_to (h : s.EarlyBounds p l S W i)
    (hx : PacketBudget.radius p.α 60 l / 2 ≤ R) (hy : 115/100 ≤ R)
    (ht : t ∈ Icc 0 S) : Confined R (W t - s.Wb t) := by
  intro x hne
  have hh := h.support _ ht (subset_tsupport _ hne)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hh.1.trans hx) (hh.2.2.trans hy)

theorem EarlyBounds.confined (h : s.EarlyBounds p l S W i)
    (hw : 2 ≤ width p.α l) (ht : t ∈ Icc 0 S) :
    Confined (width p.α l) (W t - s.Wb t) := by
  have ha := p.lower
  have hr : PacketBudget.radius p.α 60 l ≤ width p.α l :=
    Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  exact h.confined_to (by linarith) (by linarith) ht

theorem EarlyBounds.plane (h : s.EarlyBounds p l S W i)
    (hj : j+2 ≤ p.m) (hA : 2^j ≤ A) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ j (W t - s.Wb t) ∧ PlaneBound j (W t - s.Wb t) A :=
  MovingProfile.bounded_of_cb (J := fun _ => A) (h.control.uniform t ht j hj)
    (fun _ hk => by rw [mul_one]; exact (pow_le_pow_right₀ one_le_two hk).trans hA)

theorem EarlyBounds.plateau (h : s.EarlyBounds p l S W i)
    (ht : t ∈ Icc 0 S) (x : Point) (hx : |x.2| ≤ 1/2) : W t x = 1 :=
  (h.margins t ht).1 x (by linarith)

theorem glue_room (p : Tuning) :
    ∀ᶠ l : ℝ in atTop, 2 ≤ width p.α l ∧ 2 ≤ q l ∧
      2*width p.α l ≤ PacketBudget.boxSize p.α l := by
  filter_upwards [PacketBudget.radius_large (zero_lt_one.trans p.lower) p.upper
    (show (1:ℝ) ≤ 60 by norm_num) (show (0:ℝ) < 1/2 by norm_num) 0,
    StripTimes.tendsto_q.eventually_ge_atTop 2] with l hr hq
  have ha := p.lower
  have h₁ : 1 ≤ width p.α l :=
    Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have h₂ : PacketBudget.radius p.α 60 l ≤ width p.α l :=
    Real.rpow_le_self_of_one_le h₁ (by linarith)
  rw [Real.rpow_zero] at hr
  refine ⟨by linarith,hq,?_⟩
  rw [PacketBudget.boxSize,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (hq.trans (Real.self_le_rpow_of_one_le
    (StripTimes.q_ge_one l) (by norm_num))) (StripTimes.width_pos _ _).le

theorem EarlyBounds.eight (h : s.EarlyBounds p l S W 8)
    (hm : 10 ≤ p.m) (hw : 2 ≤ width p.α l) (hq : 2 ≤ q l)
    {K : ℝ} (hk : 8 ≤ K) (ht : t ∈ Icc 0 S) :
    Confined (width p.α l) (W t - s.Wb t) ∧
    ContDiff ℝ (8:ℕ) (W t - s.Wb t) ∧ PlaneBound 8 (W t - s.Wb t) (q l ^ K) := by
  refine ⟨h.confined hw ht,h.plane hm ?_ ht⟩
  refine (pow_le_pow_left₀ zero_le_two hq 8).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (StripTimes.q_ge_one _) (by norm_num; exact hk)

end GsqgSingular.EarlyEnergy.Stream
