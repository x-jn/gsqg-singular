/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripBound
public import GsqgSingular.CarrierSynthesis

@[expose] public section

/-!
# Quantitative size of the lifted carrier and its two tails

The fundamental has no degree-two contribution. Both harmonic
estimates are kept through the last step, allowing the factor
μ⁻² r₀ in front of the quadratic scale.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {ν : Measure ℝ} {Z : Coeff} {p m : ℕ} {r : C(T, ℝ)}
    {α ε ω μ Ω ρ B K r₀ L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem wave_tail_eq (W : Weights T) (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (hp : 1 ≤ p) :
    wave W hν m hZ r p - wave W hν m hZ r 1 =
      ∑ j ∈ Finset.Icc 2 p, shellWave W hν m hZ r j := by
  have he : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [wave_one, wave, he, Finset.sum_insert (by simp), add_sub_cancel_left]

theorem shell_nonneg (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) (m : ℕ) (ρ : ℝ) (j : ℕ) :
    0 ≤ formNorm ε ρ m m Z j :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (PacketBudget.spatial_nonneg _ _ _) ((hZ j k).size_nonneg h₀ hε)

theorem norm_tail_sum (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hK : 0 ≤ K) (hr₀ : 0 ≤ r₀)
    (hr : ∀ j : ℕ, 2 ≤ j → ∀ t, |r t|^j / W.w t ≤ K * r₀^j) :
    ‖wave W hν m hZ r p - wave W hν m hZ r 1‖ ≤
      (1+Ω)^m * K * finiteCost 2 p (B*r₀) (formNorm ε ρ m m Z) := by
  rw [wave_tail_eq W hν m hZ r hp, finiteCost, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  refine (norm_shellWave hν m hZ h₀ hε hω hΩ hρ (by positivity)
    (hr j (Finset.mem_Icc.mp hj).1)).trans ?_
  rw [← mul_assoc, mul_assoc ((1+Ω)^m * K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold weighted
  apply mul_le_mul_of_nonneg_right _ (shell_nonneg hZ h₀ hε m ρ j)
  have hb : r₀ ≤ B*r₀ := le_mul_of_one_le_left hr₀ hB
  exact (pow_le_pow_left₀ hr₀ hb j).trans
    (le_mul_of_one_le_left (pow_nonneg (hr₀.trans hb) _) (by simp))

theorem formNorm_harmonics (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hz : ∀ j, Z j 0 = 0) (m : ℕ) (ρ : ℝ) (j : ℕ) :
    formNorm ε ρ m m Z j =
      ∑ k ∈ harmonics j, spaceWeight ρ m (amplitudeSize ε Z m) (j,k) := by
  symm
  apply sum_harmonics j
  simp [spaceWeight, amplitudeSize, hz j, size_zero h₀ hε]

theorem cost_split (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hz : ∀ j, Z j 0 = 0)
    (m p : ℕ) (ρ x : ℝ) :
    let X := spaceWeight ρ m (amplitudeSize ε Z m)
    finiteCost 2 p x (formNorm ε ρ m m Z) =
      finiteCost 2 p x (upperMass X) + finiteCost 2 p x (firstMass X) := by
  intro X
  rw [finiteCost, finiteCost, finiteCost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weighted, weighted, weighted, ← mul_add, add_comm (upperMass _ _)]
  congr 1
  rw [formNorm_harmonics h₀ hε hz]
  exact (Finset.sum_filter_add_sum_filter_not (harmonics j)
    (fun k => |k| = 1) (fun k => X (j,k))).symm

def leadCost (Ω ρ : ℝ) (m : ℕ) (D : coefficientData) :=
  (1+Ω)^m * ∑ k ∈ harmonics 1, spatial ρ m k * |D m (1,k)|

theorem leadCost_nonneg (hΩ : 0 ≤ Ω) (ρ : ℝ) (m : ℕ) (D : coefficientData) :
    0 ≤ leadCost Ω ρ m D :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (PacketBudget.spatial_nonneg _ _ _) (abs_nonneg _))

theorem pair_bounded (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hz : ∀ j, Z j 0 = 0) {D : coefficientData}
    (hsize : ∀ b, ∀ z ∈ pairs p, amplitudeSize ε Z (b+1) z ≤ D b z * μ⁻¹^spent z.1 z.2)
    (hp : 1 ≤ p) (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hr : ∀ t, |r t| / W.w t ≤ B) :
    ‖wave W hν m hZ r 1‖ ≤ leadCost Ω ρ m D * B := by
  refine (norm_pair hν m hZ h₀ hε hω hΩ hρ hB hr).trans ?_
  rw [leadCost, mul_right_comm, formNorm_harmonics h₀ hε hz]
  refine mul_le_mul_of_nonneg_right ?_ hB
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (PacketBudget.spatial_nonneg _ _ _)
  have hc := hsize m (1,k) (mem_pairs.mpr ⟨le_rfl,hp,hk⟩)
  have he : spent 1 k = 0 := by unfold spent; split <;> rfl
  change size ε (m+1) (Z 1 k) ≤ D m (1,k) * μ⁻¹^spent 1 k at hc
  rw [he, pow_zero, mul_one] at hc
  exact (size_mono h₀ hε (hZ 1 k) (Nat.le_succ m)).trans (hc.trans (le_abs_self _))

def restCost (Ω : ℝ) (m : ℕ) (C₂ C₁ : ℝ) :=
  (1+Ω)^m * (|C₂| + |C₁|)

theorem restCost_nonneg (hΩ : 0 ≤ Ω) (m : ℕ) (C₂ C₁ : ℝ) :
    0 ≤ restCost Ω m C₂ C₁ := by unfold restCost; positivity

theorem tail_bounded (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hz : ∀ j, Z j 0 = 0)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hK : 0 ≤ K) (hr₀ : 0 ≤ r₀)
    (hr : ∀ j : ℕ, 2 ≤ j → ∀ t, |r t|^j / W.w t ≤ K * r₀^j)
    {U C₂ C₁ : ℝ} (hU : 1 ≤ U) (hu : μ⁻¹^2 * r₀ ≤ U)
    (h₂ : finiteCost 2 p (B*r₀) (upperMass (spaceWeight ρ m (amplitudeSize ε Z m))) ≤
      C₂ * r₀^2)
    (h₁ : finiteCost 2 p (B*r₀) (firstMass (spaceWeight ρ m (amplitudeSize ε Z m))) ≤
      C₁ * μ⁻¹^2 * r₀^3) :
    ‖wave W hν m hZ r p - wave W hν m hZ r 1‖ ≤
      restCost Ω m C₂ C₁ * U * (K * r₀^2) := by
  refine (norm_tail_sum hν m hZ h₀ hε hω hΩ hρ hp hB hK hr₀ hr).trans ?_
  rw [cost_split h₀ hε hz]
  have hu₂ : C₂ * r₀^2 ≤ |C₂| * U * r₀^2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hU)) (sq_nonneg _)
  have hu₁ : C₁ * μ⁻¹^2 * r₀^3 ≤ |C₁| * U * r₀^2 := by
    rw [show C₁ * μ⁻¹^2 * r₀^3 = C₁ * (μ⁻¹^2*r₀) * r₀^2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hu (by positivity) (abs_nonneg _)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (add_le_add (h₂.trans hu₂) (h₁.trans hu₁))
    (by positivity : 0 ≤ (1+Ω)^m * K)).trans_eq ?_
  unfold restCost
  ring

theorem wave_bounded {w v : Strip W ν ε m} {C₁ C₂ U : ℝ}
    (hc : 0 ≤ C₂) (hr₀ : 0 ≤ r₀) (hu : U*r₀ ≤ 1)
    (hv : ‖v‖ ≤ C₁ * r₀) (hw : ‖w-v‖ ≤ C₂ * U * r₀^2) :
    ‖w‖ ≤ (C₁+C₂) * r₀ := by
  refine (norm_le_norm_sub_add w v).trans ((add_le_add hw hv).trans ?_)
  have h := mul_le_mul_of_nonneg_left hu (mul_nonneg hc hr₀)
  linarith only [h]

end GsqgSingular.Carrier.Lift
