/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyCosts
public import GsqgSingular.RecoveryEnergyPlateau
public import GsqgSingular.RecoveryEnergyDrift

@[expose] public section

/-!
# From packet bounds to an exact enlarged plateau

The vertical contribution of the prescribed packet has a time integral
budget. The other components are bounded by negative powers of Q.
The resulting pointwise estimate applies to the true physical residual.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open MovingFrame

variable {α b first c C c' C' k S B D m : ℝ} {n i : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {W : Path}

def PacketTest (hα : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) (W : Path) : Prop :=
  (∀ x : Point, |x.1| < localZone α b i → |x.2| < 14/25 →
    (Schauder.profile z (i+1)).val (w b i • x) = 1) ∧
  (∀ t ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W t)) ∧
  ∃ v : ℝ → ℝ, OldFlow.Budget v 0 S ∧ (∫ s in (0:ℝ)..S, v s) ≤ 1/200 ∧
    ∀ᵐ t, t ∈ Ioo 0 S →
      |shear ((y i).M t) ((y i).F.e t)| ≤ Q b (i+1)^4 ∧
      ∀ x : Point, |x.1| < localZone α b i → |x.2| < 13/20 →
      ‖TrialYoung.outer hα hu B n i (localCut α b i) z (y i) t x‖ ≤ tiny b i ∧
      ‖packetDrift z y i t (W t) x‖ ≤ Q b (i+1)^4 ∧
      |(packetDrift z y i t (W t) x).2| ≤ v t

theorem budget_components {q ε u v : ℝ} {x V P : Point}
    (hq : 1 ≤ q) (hε : ε ≤ 1) (hu : |u| ≤ q^4) (hy : |x.2| < 13/20)
    (hp : ‖P‖ ≤ q^4) (hv : |P.2| ≤ v) (he : ‖V-P‖ ≤ 4*ε) :
    |u*x.2 + V.1| ≤ 6*q^4 ∧ |V.2| ≤ v + 4*ε := by
  have hu' : |u*x.2| ≤ q^4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg u) (by linarith)).trans hu
  have h₁ : |V.1| ≤ 4*ε + q^4 :=
    (norm_fst_le V).trans ((norm_le_norm_sub_add V P).trans (add_le_add he hp))
  have h₂ : |V.2-P.2| ≤ 4*ε := (norm_snd_le (V-P)).trans he
  exact ⟨(abs_add_le _ _).trans (by linarith only [hu',h₁,hε,one_le_pow₀ (n := 4) hq]),
    by linarith only [h₂,hv,abs_sub_abs_le_abs_sub V.2 P.2]⟩

theorem PacketTest.budget (hb : 800 ≤ b) (hk : 8 * kernelMass α ≤ b) (hm : 1 ≤ m)
    (hf : 0 < first) (hp : physical hα hu n B z S) (hS : S ≤ T b)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y) (hi : i+1 ≤ n)
    (hroom : ∀ x : Point, |x.1| < localZone α b i → |x.2| < 13/20 →
      ‖x‖ + 2 * localCut α b i ≤ 2 * localWidth α b i)
    (hcost : 8*GlobalEnergy.testRadius α b i + 4*(T b * (6 * Q b (i+1)^4)) ≤
      localZone α b i)
    (hy : ∀ t ∈ Icc 0 S, ∀ x : Point, ‖youngForce hα hu B n z y i t x‖ ≤ 2 * tiny b i)
    (he : ∀ t ∈ Icc 0 S, Improved α b D m i (span y first t (i+1)) (TrialUpdate.axis y (i+1) t)
      (strip hα hu.le B (T_pos b) n z (i+1) t) (W t))
    (h : PacketTest hα hu B S n z y i W) :
    MovingBudget hα hu B n z y hS i := by
  obtain ⟨h₀,hW,v,hv,hv',hae⟩ := h
  have htiny : 0 ≤ 4 * tiny b i := mul_nonneg (by norm_num) (tiny_pos b i).le
  have h₄ : 0 ≤ 6 * Q b (i+1)^4 := by positivity
  have hi' : IntervalIntegrable (fun _ => 4 * tiny b i) volume 0 S := intervalIntegrable_const
  refine ⟨localZone α b i,fun _ => 6 * Q b (i+1)^4,fun t => v t + 4 * tiny b i,
    ⟨⟨intervalIntegrable_const,fun _ _ => h₄⟩,
     ⟨hv.integrable.add hi',fun t ht => add_nonneg (hv.nonneg t ht) htiny⟩,?_⟩,?_,?_,h₀⟩
  · filter_upwards [hae] with t h ht
    obtain ⟨hs,htest⟩ := h ht
    intro x hx hz
    obtain ⟨ho,hP,hV⟩ := htest x hx hz
    have ht' := Ioo_subset_Icc_self ht
    have ht'' := Icc_subset_Icc_right hS ht'
    have hr : |localRate α y i t (Schauder.amplitude z (i+1))| ≤ 4 * H b (i+1) := by
      have hpos := (y i).F.δ_pos (w_pos b i) ht''
      rw [localRate,GlobalEnergy.factor,abs_of_pos (mul_pos (amplitude_pos hf z (i+1))
        (Real.rpow_pos_of_pos hpos _))]
      exact factor_bound hα hu hf hg ha hi ht''
    have hcomp := comparison_cost (by linarith) hk hm i hr
    have hres := residual_error hp hS hi ht' hf (hW t ht') (he t ht') (hroom x hx hz)
    exact budget_components (one_le_Q b (i+1)) (tiny_le_one b i) hs hz hP hV
      (hres.trans ((add_le_add (add_le_add ho hcomp) (hy t ht' x)).trans_eq (by ring)))
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hS h₄) (by norm_num : (0:ℝ) ≤ 4)) _) hcost
  · rw [intervalIntegral.integral_add hv.integrable hi',intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
    linarith only [hv',tiny_time hb i,mul_le_mul_of_nonneg_right hS htiny]

end Geometry
end GsqgSingular.RecoveryEnergy
