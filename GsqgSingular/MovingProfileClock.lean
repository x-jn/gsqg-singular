/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TimeChange
public import GsqgSingular.PacketBudgetTime
public import GsqgSingular.Stretch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# The time integral of a moving wave

Change variables on the actual late interval. The integrability of
both sides is verified independently of the substitution identity.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget FirstScale TimeChange

variable {a T l f c G E : ℝ} {v F : ℝ → ℝ}

def amplitude (l f s : ℝ) := start l * Real.exp (growth f (nextScale l)*s)

theorem amplitude_pos (hl : 0 < l) (f s : ℝ) : 0 < amplitude l f s := by
  have hL := Real.rpow_pos_of_pos hl (5/4:ℝ)
  exact mul_pos (Real.rpow_pos_of_pos hL _) (Real.exp_pos _)

theorem amplitude_eq (hl : 0 < l) (f s : ℝ) :
    amplitude l f s = Stretch.wave (nextScale l)⁻¹ f s := by
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  rw [amplitude,start,Stretch.wave,growth,Real.rpow_neg hL.le,inv_pow,inv_pow,
    div_eq_mul_inv,show nextScale l ^ (78:ℝ) = nextScale l ^ (78:ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (nextScale l) 78]

theorem amplitude_cont (l f : ℝ) : Continuous (amplitude l f) := by
  unfold amplitude
  fun_prop

theorem rescaled_continuous (h : Change a T v) : ContinuousOn (clock T v) (Icc a T) :=
  fun t ht => (h.derivative t ht).continuousWithinAt

theorem physical_integral (h : Change a T v) (hv : ContinuousOn v (Icc a T))
    (l f : ℝ) :
    IntervalIntegrable (fun t => amplitude l f (clock T v t) * v t) volume a T ∧
    (∫ t in a..T, amplitude l f (clock T v t) * v t) =
      ∫ s in clock T v a..0, amplitude l f s := by
  have hs := rescaled_continuous h
  refine ⟨(((amplitude_cont l f).comp_continuousOn hs).mul hv).intervalIntegrable_of_Icc
    h.start,?_⟩
  have he (x) (hx : x ∈ Ioo (min a T) (max a T)) :
      HasDerivAt (clock T v) (v x) x := by
    rw [min_eq_left h.start,max_eq_right h.start] at hx
    exact (h.derivative x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hj := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := a) (b := T) (g := amplitude l f) (f := clock T v) (f' := v)
    (by rwa [uIcc_of_le h.start]) he (fun x hx => by
      rw [min_eq_left h.start,max_eq_right h.start] at hx
      exact (h.pos x (Ioo_subset_Icc_self hx)).le)
  rw [clock_final] at hj
  exact hj

theorem integrated_majorant (ha : a ∈ Icc 0 T) (h : Change a T v)
    (hv : ContinuousOn v (Icc 0 T)) (hG : 0 ≤ G)
    (hF : IntervalIntegrable F volume 0 T)
    (h₁ : (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ))
    (h₂ : |clock T v a| ≤ (q l)^2)
    (h₃ : ∀ t ∈ Icc 0 a, F t ≤ G * v t)
    (h₄ : ∀ t ∈ Icc a T, F t ≤ G *
      (epsilon l ^ 2 * v t + amplitude l f (clock T v t) * v t)) :
    (∫ t in (0:ℝ)..T, F t) ≤ G * (q l ^ (-1000:ℝ) + q l ^ (2:ℝ) * epsilon l^2 +
      ∫ s in clock T v a..0, amplitude l f s) := by
  have hT := ha.1.trans ha.2
  have hs : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc le_rfl ha.2
  have hr : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have hs' := hF.mono_set (c := 0) (d := a) (by rwa [uIcc_of_le ha.1,uIcc_of_le hT])
  have hr' := hF.mono_set (c := a) (d := T) (by rwa [uIcc_of_le ha.2,uIcc_of_le hT])
  have iv : IntervalIntegrable v volume 0 a := (hv.mono hs).intervalIntegrable_of_Icc ha.1
  have iw : IntervalIntegrable v volume a T := (hv.mono hr).intervalIntegrable_of_Icc ha.2
  obtain ⟨hi,hm⟩ := physical_integral h (hv.mono hr) l f
  have hb : (∫ t in a..T, v t) ≤ (q l)^2 := (le_abs_self _).trans (by
    rwa [clock,abs_neg] at h₂)
  have hu := intervalIntegral.integral_mono_on ha.1 hs' (iv.const_mul G) h₃
  have hw := intervalIntegral.integral_mono_on ha.2 hr'
    (((iw.const_mul (epsilon l^2)).add hi).const_mul G) h₄
  rw [intervalIntegral.integral_const_mul] at hu
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (iw.const_mul (epsilon l^2)) hi,intervalIntegral.integral_const_mul,hm] at hw
  rw [← intervalIntegral.integral_add_adjacent_intervals hs' hr',Real.rpow_two]
  refine (add_le_add hu hw).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    rw [add_assoc,mul_comm ((q l)^2)]
    exact add_le_add h₁ (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) le_rfl)) hG

theorem total_budget (hc : 0 < c) (hG : 0 < G) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T f : ℝ} {v F : ℝ → ℝ}, c ≤ f →
      a ∈ Icc 0 T → Change a T v → ContinuousOn v (Icc 0 T) →
      IntervalIntegrable F volume 0 T →
      (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) →
      |clock T v a| ≤ (q l)^2 →
      (∀ t ∈ Icc 0 a, F t ≤ G * v t) →
      (∀ t ∈ Icc a T, F t ≤ G *
        (epsilon l ^ 2 * v t + amplitude l f (clock T v t) * v t)) →
      (∫ t in (0:ℝ)..T, F t) ≤ nextScale l ^ (-37:ℝ) := by
  filter_upwards [time_budget hc hG zero_lt_one] with l hl
  intro a T f v F hf ha h hv hF h₁ h₂ h₃ h₄
  exact (integrated_majorant ha h hv hG.le hF h₁ h₂ h₃ h₄).trans
    (hl f hf (clock T v a)).1

end GsqgSingular.MovingProfile
end
