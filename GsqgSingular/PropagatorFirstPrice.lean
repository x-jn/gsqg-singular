module

public import GsqgSingular.PropagatorGraphPaths

@[expose] public section

/-! # Sharp comparison of the first source and path summands

The two exponents in the comparison follow from the discount on the
principal band and the factor P multiplying the jet price. The
constants remain unchanged under refinement of the lattice.
-/

noncomputable section
namespace GsqgSingular.Propagator.FirstWeights

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Observation)
open scoped ENNReal

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {L η r₀ a P : ℝ} {ρ : ℝ → ℝ}
    {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : FirstWeights L η r₀ a ρ) (O : Observation E M H)

theorem energy_price (hL : 1 ≤ L) (k : ℝ) :
    L^41 * energyDiscount L k ≤ energyRate L k * L^78 ∧
    energyRate L k * L^78 ≤ L^82 * energyDiscount L k := by
  have hl := zero_lt_one.trans_le hL
  unfold energyRate energyDiscount
  split
  · rw [show L^41 * (1/L^5) = L^36 by field_simp,
      show 1/L * L^78 = L^77 by field_simp,show L^82 * (1/L^5) = L^77 by field_simp]
    exact ⟨pow_le_pow_right₀ hL (by decide),le_rfl⟩
  rw [mul_one,mul_one,show 1/L^17 * L^78 = L^61 by field_simp]
  exact ⟨pow_le_pow_right₀ hL (by decide),pow_le_pow_right₀ hL (by decide)⟩

theorem jet_price (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20)) :
    L^41 ≤ P/L^37 * L^78 ∧ P/L^37 * L^78 ≤ L^82 := by
  have hl := zero_lt_one.trans_le hL
  rw [show P/L^37 * L^78 = P * L^41 by field_simp]
  refine ⟨le_mul_of_one_le_left (by positivity) hp.1,?_⟩
  refine (mul_le_mul_of_nonneg_right hp.2 (show 0 ≤ L^41 by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hL (by decide)

def sourceMode (P k : ℝ) (u : C(Icc a 0,Jet E M)) :=
  (energyRate L k * L^78) * (D.graph O).energy.value (height ∞ k) k u +
    (P/L^37 * L^78) * ∑ j ∈ Finset.range (M+1), ((D.graph O).jet j).value (height ∞ k) k u

theorem sourceMode_bounds (hp : P ∈ Icc 1 (L^20)) (k : ℝ) (u : C(Icc a 0,Jet E M)) :
    L^41 * graphMode (D.graph O) ∞ k u ≤ D.sourceMode O P k u ∧
    D.sourceMode O P k u ≤ L^82 * graphMode (D.graph O) ∞ k u := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  have he := energy_price D.large k
  have hj := jet_price D.large hp
  have ha := (D.graph O).energy.value_nonneg (height ∞ k) k u
  have hb := Finset.sum_nonneg (s := Finset.range (M+1))
    (fun j _ => ((D.graph O).jet j).value_nonneg (height ∞ k) k u)
  rw [graphMode,sourceMode,mul_add (L^41),mul_add (L^82),← mul_assoc (L^41),
    ← mul_assoc (L^82)]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right he.1 ha) (mul_le_mul_of_nonneg_right hj.1 hb),
    add_le_add (mul_le_mul_of_nonneg_right he.2 ha) (mul_le_mul_of_nonneg_right hj.2 hb)⟩

theorem mode_le_sourceMode (hp : P ∈ Icc 1 (L^20)) (k : ℝ) (u : C(Icc a 0,Jet E M)) :
    graphMode (D.graph O) ∞ k u ≤ D.sourceMode O P k u := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  exact (le_mul_of_one_le_left (graphMode_nonneg ..) (one_le_pow₀ D.large)).trans
    (D.sourceMode_bounds O hp k u).1

theorem sourceMode_add (hp : P ∈ Icc 1 (L^20)) (k : ℝ) (u v : C(Icc a 0,Jet E M)) :
    D.sourceMode O P k (u+v) ≤ D.sourceMode O P k u + D.sourceMode O P k v := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  have hl := zero_lt_one.trans_le D.large
  have hp' := zero_lt_one.trans_le hp.1
  have hr : 0 ≤ energyRate L k := by unfold energyRate; split <;> positivity
  unfold sourceMode
  rw [add_add_add_comm (_ * _) (_ * _),← mul_add,← mul_add (P/L^37 * L^78),
    ← Finset.sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left ((D.graph O).energy.value_add ..) (by positivity))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      ((D.graph O).jet j).value_add ..) (by positivity))

theorem sourceMode_smul (P k : ℝ) (z : ℂ) (u : C(Icc a 0,Jet E M)) :
    D.sourceMode O P k (z • u) = ‖z‖ * D.sourceMode O P k u := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  simp only [sourceMode,probe_smul,← Finset.mul_sum]
  ring

end GsqgSingular.Propagator.FirstWeights
