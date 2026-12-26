/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyProfile
public import GsqgSingular.PacketBudgetTime
public import GsqgSingular.WaveClockTransport
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Integrating the scalar packet error on the physical interval

The clock is the one determined by the actual layer amplitude and
moving width. A single threshold suffices for every frozen frequency
bounded below by the fixed positive lower endpoint.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open StripTimes

variable {α b c C c' C' first S f a U G l lo : ℝ} {i n : ℕ}
  {Ω : ℕ → Window} {z : Trials Ω α b first c C} {y : ℕ → Stage b}
  {v : ℝ → ℝ}

def movingRate (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) :=
  localRate α y i t (Schauder.amplitude z (i+1))

theorem rate_change (hf : 0 < first) :
    ContinuousOn (movingRate z y i) (Icc 0 (T b)) ∧
    TimeChange.Change 0 (T b) (movingRate z y i) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 (T b)) : 0 < (y i).F.δ (w b i) t :=
    (y i).F.δ_pos (w_pos _ _) ht
  have h : ContinuousOn (movingRate z y i) (Icc 0 (T b)) :=
    continuousOn_const.mul ((span_continuous y first (i+1)).rpow_const
      (fun t ht => Or.inl (hd t ht).ne'))
  exact ⟨h,TimeChange.change (left_mem_Icc.mpr (T_pos b).le) h fun t ht =>
    mul_pos (amplitude_pos hf z (i+1)) (Real.rpow_pos_of_pos (hd _ ht) _)⟩

theorem q_next (b : ℝ) (i : ℕ) : q (L b i) = Q b (i+1) := by
  rw [Q,L_succ]
  rfl

theorem rate_capacity (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hg : Growth b c' C' n (lengths y))
    (ha : Matched n z y) (hi : i+1 ≤ n) :
    -TimeChange.clock (T b) (movingRate z y i) 0 ≤ q (L b i) ^ 5 := by
  have hc := (rate_change (z := z) (y := y) (i := i) hf).1
  have ht := (T_pos b).le
  have hi' : IntervalIntegrable (movingRate z y i) volume 0 (T b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hc.integrableOn_Icc)
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 (T b)) : movingRate z y i t ≤ 4 * H b (i+1) :=
    factor_bound hα hu hf hg ha hi ht
  rw [TimeChange.clock,neg_neg,q_next]
  refine (intervalIntegral.integral_mono_on ht hi' intervalIntegrable_const h₁).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  refine (mul_le_mul (GlobalEnergy.time_le_Q hb (i+1))
    (shear_cost (by linarith) (by linarith : 4 ≤ b) i)
    (mul_nonneg (by norm_num) (H_pos _ _).le) (Q_pos _ _).le).trans_eq ?_
  ring

def carrier (l f : ℝ) (s : ℝ) :=
  PacketBudget.start l * Real.exp (FirstScale.growth f (nextScale l) * s)

def majorant (l f G : ℝ) (s : ℝ) :=
  G * (q l ^ (-1005:ℝ) + carrier l f s)

def physicalMajorant (l f G U : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  v t * majorant l f G (TimeChange.clock U v t)

theorem carrier_continuous (l f : ℝ) : Continuous (carrier l f) := by
  unfold carrier
  fun_prop

theorem majorant_integral (hG : 0 ≤ G) (ha : -a ≤ q l ^ 5) :
    (∫ s in a..(0:ℝ), majorant l f G s) ≤
      G * (q l ^ (-1000:ℝ) + q l ^ (2:ℝ)*epsilon l^2 + ∫ s in a..(0:ℝ), carrier l f s) := by
  have hk := q_pos l
  have h := mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos hk (-1005)).le
  rw [← Real.rpow_natCast,← Real.rpow_add hk,
    show ((5:ℕ):ℝ) + (-1005:ℝ) = -1000 by norm_num] at h
  unfold majorant
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    ((carrier_continuous l f).intervalIntegrable _ _),intervalIntegral.integral_const,
    zero_sub,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (h.trans (le_add_of_nonneg_right (by positivity))) _) hG

theorem carrier_substitution (hl : 0 < l) (hG : 0 ≤ G) (hv : TimeChange.Change 0 U v) :
    OldFlow.Budget (physicalMajorant l f G U v) 0 U ∧
    (∫ t in (0:ℝ)..U, physicalMajorant l f G U v t) =
      ∫ s in TimeChange.clock U v 0..(0:ℝ), majorant l f G s := by
  have hcont : Continuous (majorant l f G) :=
    continuous_const.mul (continuous_const.add (carrier_continuous _ _))
  have ha := (hv.forward (left_mem_Icc.mpr hv.start)).2
  obtain ⟨hi,he⟩ := hv.substitution (F := majorant l f G) hcont.continuousOn.integrableOn_Icc
  simp only [smul_eq_mul,TimeChange.span] at hi he
  refine ⟨⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hv.start).mpr hi,?_⟩,?_⟩
  · intro t ht
    refine mul_nonneg (hv.pos t ht).le (mul_nonneg hG (add_nonneg
      (Real.rpow_pos_of_pos (q_pos _) _).le ?_))
    have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
    exact (mul_pos (Real.rpow_pos_of_pos hL _) (Real.exp_pos _)).le
  · rw [intervalIntegral.integral_of_le hv.start,intervalIntegral.integral_of_le ha,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
    exact he

theorem carrier_budget (hα : 1 < α) (hlo : 0 < lo) (hG : 0 < G) :
    ∀ᶠ b : ℝ in atTop, ∀ i (f : ℝ) (v : ℝ → ℝ), lo ≤ f →
      TimeChange.Change 0 (T b) v → -TimeChange.clock (T b) v 0 ≤ q (L b i) ^ 5 →
      ∀ S ∈ Icc 0 (T b), OldFlow.Budget (physicalMajorant (L b i) f G (T b) v) 0 S ∧
        5 * kernelMass α *
          (∫ t in (0:ℝ)..S, physicalMajorant (L b i) f G (T b) v t) ≤ 1/200 := by
  have hk := kernelMass_nonneg hα
  have hc : 0 < (5 * kernelMass α + 1) * G := by positivity
  filter_upwards [eventually_all_L
    (PacketBudget.time_budget hlo hc (by norm_num : (0:ℝ)<1/25))] with b hb
  intro i f v hf hv ha S hS
  obtain ⟨hfull,he⟩ := carrier_substitution (f := f) (L_pos b i) hG.le hv
  refine ⟨⟨hfull.sub le_rfl hS.1 hS.2,fun _ ht =>
    hfull.nonneg _ (Icc_subset_Icc_right hS.2 ht)⟩,?_⟩
  have hu := hb i f hf (TimeChange.clock (T b) v 0)
  have h₁ := hfull.part le_rfl hS.1 hS.2
  have h₂ := hfull.pos le_rfl hS.1 hS.2
  refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) h₁ h₂ (by positivity)).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (majorant_integral hG.le ha)
    (by positivity : 0 ≤ 5 * kernelMass α + 1)).trans ?_
  rw [← mul_assoc]
  exact hu.1.trans (hu.2.trans_eq (by norm_num))

end Geometry
end GsqgSingular.RecoveryEnergy

