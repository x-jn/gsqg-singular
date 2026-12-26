/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyCarrier

@[expose] public section

/-!
# The motion budget from scalar strip estimates

The scalar bound uses the prescribed strip clock. The exact packet
rate agrees with it after the amplitude is matched.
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

variable {α b c C c' C' first S f G lo : ℝ} {i n : ℕ}
  {Ω : ℕ → Window} {z : Trials Ω α b first c C} {y : ℕ → Stage b}

theorem clock_eq (hf : 0 < first) (ha : Matched n z y) (hi : i+1 ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    TimeChange.clock (T b) (movingRate z y i) t =
      TimeChange.clock (T b) (LayerScale.rate α b (lengths y) (i+1)) t := by
  rw [TimeChange.clock,TimeChange.clock]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.2]
  intro r hr
  rw [movingRate,localRate,GlobalEnergy.factor,ha _ hi]
  exact LayerScale.clock (b := b) (g := lengths y) (i := i+1) (t := r) α hf (fun j _ => (y j).F.positive _ (right_mem_Icc.mpr (T_pos b).le))
    (fun j _ => (y j).F.positive _ (Icc_subset_Icc_left ht.1 hr))

theorem epsilon_reserve :
    ∀ᶠ b : ℝ in atTop, ∀ i, epsilon (L b i)^2 ≤ q (L b i) ^ (-1005:ℝ) := by
  filter_upwards [eventually_all_L (PacketBudget.eps_small zero_lt_one 1005)]
    with b hh i
  have hq := q_pos (L b i)
  have he := epsilon_pos (L b i)
  have he' : epsilon (L b i) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_pos_of_pos
      (show 0 < nextScale (L b i) from Real.rpow_pos_of_pos (L_pos b i) _) _).le)
  rw [Real.rpow_neg hq.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hq _),mul_comm]
  exact (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right he.le he')
    (Real.rpow_pos_of_pos hq _).le).trans (hh i)

/-- A condition only on the prescribed scalar profiles. The base is
constant along horizontals, with no bound on its transverse derivative. -/
def Departure (z : Trials Ω α b first c C) (y : ℕ → Stage b)
    (i : ℕ) (W : Path) (S lo G : ℝ) : Prop :=
  (∀ x : Point, |x.1| < localZone α b i → |x.2| < 14/25 →
    (Schauder.profile z (i+1)).val (w b i • x) = 1) ∧
  (∀ t ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W t)) ∧
  ∃ (g : Field) (f : ℝ), lo ≤ f ∧ ContDiff ℝ 1 g ∧ (∀ p, fderiv ℝ g p (1,0) = 0) ∧
    (∀ p : Point, |p.2| ≤ 17/20 → g p = 1) ∧
    ∀ᵐ t, t ∈ Ioo 0 S →
      (∀ p, W t p ∈ Icc 0 1) ∧ (∀ p : Point, |p.2| ≤ 17/20 → W t p = 1) ∧
      (∀ p, |W t p - g p| ≤ G * (epsilon (L b i)^2 + carrier (L b i) f
        (TimeChange.clock (T b) (LayerScale.rate α b (lengths y) (i+1)) t)))

theorem motion_eventually (hα : 1 < α) (hu : α < 2) (hlo : 0 < lo) (hG : 0 < G) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c C c' C' S : ℝ} {n i : ℕ} {Ω : ℕ → Window}
      (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : Path),
      0 < first → S ∈ Icc 0 (T b) → Growth b c' C' n (lengths y) → Matched n z y →
      i+1 ≤ n → Departure z y i W S lo G → Motion z y i W S := by
  filter_upwards [eventually_ge_atTop (40:ℝ),eventually_ge_atTop (20*kernelMass α),
    carrier_budget hα hlo hG,epsilon_reserve] with b hb hk hc he
  intro first c C c' C' S n i Ω z y W hf hS hg ha hi h
  obtain ⟨hinit,hr,g,f,hf',hb₀,hb₁,hb₂,hdep⟩ := h
  have hν := (rate_change (z := z) (y := y) (i := i) hf).2
  obtain ⟨hv,hv'⟩ := hc i f _ hf' hν (rate_capacity hα hu hb hf hg ha hi) S hS
  refine motion_of_departure hα hu (by linarith) hk hS.2 hf hg ha hi hinit hr
    hb₀ hb₁ hb₂ hv hv' ?_
  filter_upwards [hdep] with t ht htime
  obtain ⟨hw,hflat,hdiff⟩ := ht htime
  refine ⟨hw,hflat,?_⟩
  intro p
  have ht' := Icc_subset_Icc_right hS.2 (Ioo_subset_Icc_self htime)
  have hpos := hν.pos t ht'
  change |movingRate z y i t| * |W t p - g p| ≤ _
  rw [abs_of_pos hpos,physicalMajorant,majorant,clock_eq hf ha hi ht']
  exact mul_le_mul_of_nonneg_left ((hdiff p).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (he i) _) hG.le)) hpos.le

end Geometry
end GsqgSingular.RecoveryEnergy

