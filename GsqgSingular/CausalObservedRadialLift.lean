/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedClose
public import GsqgSingular.RecoveryEnergyNesting

@[expose] public section

/-!
# A scale-independent radial velocity estimate on the actual finite rows

The coefficient is fixed before choosing the row length, physical clock
or trial point. Only the first generation can cost a power of the base.
The discrepancy test for the remaining generations is essential.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open Scales FrameChain FiniteHistory LayerScale
open PV PV.Convolution
open TrialUpdate (Trials)

variable {α b first c C m D A : ℝ}

def RadialOn (α b first R : ℝ) (n : ℕ) (g : Lengths) (q : ℕ → Path) : Prop :=
  ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), ∀ z,
    ‖amplitude α b first g i • Synthesis.velocity α (q i t) z‖ ≤ R * H b i * ‖z‖

set_option maxHeartbeats 1400000
set_option maxRecDepth 5200

theorem radial_of_recovered (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m)
    (hD : 0 ≤ D) (hA : 1 ≤ A) :
    ∀ᶠ b : ℝ in atTop, ∃ R > 0, ∀ {Ω : ℕ → Schauder.Window} {first c C C' B : ℝ}
      {n : ℕ} {x : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path},
      0 < first → first ≤ 1 → Growth b c C' n (lengths y) →
      RecoveryEnergy.Bounds ha hu B (T b) D m n x y W →
      RecoveryEnergy.Plateaus ha hu B (T b) n x y →
      (∀ i < n, ∀ t ∈ Icc 0 (T b), ∃ G, LaterProfile α b A i G (W i t)) →
      RadialOn α b first R n (lengths y) (strip ha hu.le B (T_pos b) n x) := by
  obtain ⟨K,hK,hrad⟩ := radial ha hu
  filter_upwards [eventually_ge_atTop 40,interpolation_budget ha hu hm D] with b hb hcost
  let U := max (globalBound b D 0) (3*(2*A)+5)
  have hu₁ : 1 ≤ U := (one_le_globalBound hD b 0).trans (le_max_left _ _)
  have hu₀ := zero_lt_one.trans_le hu₁
  refine ⟨8*K*U,by positivity,?_⟩
  intro Ω first c C C' B n x y W hf hf' hg hbr hpl hmodel i hi t ht z
  let q := strip ha hu.le B (T_pos b) n x
  let δ := RecoveryEnergy.span y first t i
  have hδ : 0 < δ := hg.width hf hi ht
  have hq : SmoothPeriodic (q i t) := strip_regular ha hu.le B (T_pos b) n x i ht
  have hgrad (v : Point) : δ * ‖fderiv ℝ (q i t) v‖ ≤ U * (1 + radius v / δ) := by
    have hnn := div_nonneg (radius_nonneg v) hδ.le
    have hj : GlobalEnergy.SupBound δ 4 (q i t) (Q b i ^ D) := hbr.1 t ht i hi
    cases i with
    | zero =>
      have h₀ := derivative_of_jets hδ (Real.rpow_nonneg (Q_pos _ _).le _) hj v
      exact h₀.trans ((show globalBound b D 0 ≤ U from le_max_left _ _).trans
        (le_mul_of_one_le_right hu₀.le (le_add_of_nonneg_right hnn)))
    | succ i =>
      obtain ⟨_,hW,_,_,hder,_⟩ := hmodel i hi t ht
      have he := TrialUpdate.axis_unit y (i+1) ht
      have hd := hW.differentiable (by simp)
      have he' := physical_discrepancy hδ he hq.1.continuous hW.continuous (hbr.2 i hi t ht)
      have hv := graded_of_local_l2 hδ (by linarith : 1 ≤ 2*A) hD
        (hcost i).1 (accuracy_pos m b i).le (hcost i).2 hq.1
        (hd.comp (δ⁻¹ • MovingFrame.transpose (TrialUpdate.axis y (i+1) t)).differentiable)
        hj (physical_derivative hδ he hd hder) he' v
      exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hnn]))
  have hvel := hrad hδ hu₁ hq (strip_value ha hu.le B (T_pos b) n x i ht)
    (strip_even ha hu.le B (T_pos b) n x i ht) (hpl.ball hf hf' hb le_rfl i hi t ht) hgrad z
  have hrate := amplitude_rate (zero_lt_one.trans ha) hu.le hf hg hi ht
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hvel (abs_nonneg _)).trans ?_
  calc
    _ = K * U * (|amplitude α b first (lengths y) i| * δ ^ (-α)) * radius z := by ring
    _ ≤ K * U * (4 * H b i) * (2 * ‖z‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrate (by positivity))
        (radius_le_twice z) (radius_nonneg _) (by have := H_pos b i; positivity)
    _ = _ := by ring

end GsqgSingular.Causal.Observed
