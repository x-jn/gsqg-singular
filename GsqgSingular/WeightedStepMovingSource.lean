/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepCommon
public import GsqgSingular.WeightedStepWindow
public import GsqgSingular.WeightedStepEnergy

@[expose] public section

/-!
# The three potential bounds for a moving strip

The early source is bounded only in the weighted sum of the jet
components. This implies the energy source estimate needed on that
interval. The two bounds on the late interval are kept separate.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open scoped Real

variable {α ε R s L P f Q S h k a i : ℝ} {M b c : ℕ} {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def earlyWeight (L Q h S : ℝ) (b : ℕ) :=
  Q^b * amplitude (1/L^78) h (-S)

def movingV (L Q h S : ℝ) (b : ℕ) :=
  energyWeight (earlyWeight L Q h S b) (1/L^78) h S

def movingJ (α L Q h S : ℝ) (c : ℕ) :=
  jetWeight (Q^c) (jetRatio α L) (1/L^78) h S

/-- The actual source inequalities at a selected frequency. They do
not assume any estimate for the solution or its initial trace. -/
def MovingSource (L P f Q S h : ℝ) (b c : ℕ) (k a i : ℝ) (A : ℕ → ℝ)
    (N : Course ε M s) : Prop :=
  let ρ := movingRadius f P Q S
  let ω := earlyWeight L Q h S b
  let W := movingJ α L Q h S c
  (0 ≤ a ∧ 0 ≤ i ∧ ∀ j ≤ M, 0 ≤ A j) ∧
  (∀ᵐ r ∂volume.restrict (Icc s (-S)), Real.exp (ρ r*|k|) *
    (∑ j ∈ Finset.range (M+1), horizontal M k j * jetNorm (extend N) j r) ≤ ω*i) ∧
  (∀ᵐ r ∂volume.restrict (Icc (-S) 0), Real.exp (ρ r*|k|) * (1+|k|)^M *
    ‖w.embed M (extend N r)‖ ≤ (1/L^78) * amplitude (1/L^78) h r * a) ∧
  (∀ j ≤ M, ∀ᵐ r ∂volume.restrict (Icc (-S) 0), Real.exp (ρ r*|k|) *
    horizontal M k j * jetNorm (extend N) j r ≤ 1/L^78 * W j r * A j)

abbrev MovingEstimates (L P f Q S h : ℝ) (b c : ℕ) (C D k a i : ℝ) (A : ℕ → ℝ)
    (X : Course ε M s) : Prop :=
  let ρ := movingRadius f P Q S
  let Z := common (-(Q^2)) X
  LinearEstimates M L P S C D k a i
    (graphEnergy (energyMap w σ M) ρ (movingV L Q h S b) k Z) A
    (graphJets ρ (movingJ α L Q h S c) k Z)

variable {w} {N X : Course ε M s}

theorem MovingSource.neg (hN : MovingSource w L P f Q S h b c k a i A N) :
    MovingSource w L P f Q S h b c (-k) a i A (barPath N) := by
  simp only [MovingSource,abs_neg,horizontal,jetNorm,extend_bar,Function.comp_apply,
    barMap_apply,bar_component_norm,embed_bar_norm] at hN ⊢
  exact hN

theorem MovingEstimates.neg {C D : ℝ}
    (hX : MovingEstimates w σ L P f Q S h b c C D k a i A X) :
    MovingEstimates w σ L P f Q S h b c C D (-k) a i A (barPath X) := by
  unfold MovingEstimates
  dsimp only
  rw [common_bar]
  exact linear_neg (bar_energyMap w σ) hX

theorem early_energy_point (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (N : ℝ → Jet (domain ε) M) (r k : ℝ) :
    (1+|k|)^M * ‖w.embed M (N r)‖ ≤
      2 * ∑ j ∈ Finset.range (M+1), horizontal M k j * jetNorm N j r := by
  have h₂ : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have h₁ : ‖w.embed M (N r)‖ ≤ 2 * jetNorm N 0 r := by
    rw [← sqrt_energyMap w σ]
    exact mul_le_mul h₂ (energyMap_bound w σ _) (norm_nonneg _) (by norm_num)
  have h₀ : 0 ∈ Finset.range (M+1) := Finset.mem_range.mpr (Nat.zero_lt_succ M)
  have hS := Finset.single_le_sum (f := fun j => horizontal M k j * jetNorm N j r)
    (fun j _ => mul_nonneg (horizontal_nonneg M k j) (jetNorm_nonneg N j r)) h₀
  rw [horizontal,Nat.sub_zero] at hS
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+|k|)^M)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hS (by norm_num)

include σ in
theorem MovingSource.early (hN : MovingSource w L P f Q S h b c k a i A N) (hk : 0 ≤ k) :
    ∀ᵐ r ∂volume.restrict (Icc s (-S)),
      Real.exp (movingRadius f P Q S r*k) * (1+|k|)^M * ‖w.embed M (extend N r)‖ ≤
        2 * earlyWeight L Q h S b * i := by
  filter_upwards [hN.2.1] with r hr
  rw [abs_of_nonneg hk] at hr
  have he := early_energy_point w σ (extend N) r k
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

theorem MovingSource.late (hN : MovingSource w L P f Q S h b c k a i A N) (hk : 0 ≤ k) :
    ∀ᵐ r ∂volume.restrict (Icc (-S) 0),
      Real.exp (movingRadius f P Q S r*k) * (1+|k|)^M * ‖w.embed M (extend N r)‖ ≤
        1/L^78 * amplitude (1/L^78) h r * a := by
  simpa only [abs_of_nonneg hk] using hN.2.2.1

end GsqgSingular.WeightedStep
