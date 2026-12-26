/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetFiber

@[expose] public section

/-!
# A finite induction with loss of spatial derivatives

The seed, interaction constants and order-shift function are fixed
before μ and the coefficient norms. The recursive upper bound does
not depend on either. The induction never evaluates a coefficient
at the output degree on the right-hand side.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

abbrev coefficientData := ℕ → ℕ × ℤ → ℝ
abbrev kernelData := ℕ → ℕ × ℤ → wordCost
abbrev orderShift := ℕ → ℕ × ℤ → ℕ

def envelope (p : ℕ) (base : coefficientData) (W : kernelData) (next : orderShift) :
    ℕ → coefficientData
  | 0 => base
  | d+1 => fun b z =>
      if z.1 ≤ 1 then base b z else
        componentMass p z.1 z.2
          (productMass (W b z) (envelope p base W next d (next b z)))

theorem envelope_nonneg {p : ℕ} {base : coefficientData} {W : kernelData}
    (next : orderShift)
    (hb : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ base b z)
    (hw : ∀ b, ∀ z ∈ Carrier.pairs p, ∀ n ∈ Icc 2 z.1,
      ∀ v ∈ Carrier.fiber p n z.1 z.2, 0 ≤ W b z n v)
    (d b : ℕ) : ∀ z ∈ Carrier.pairs p, 0 ≤ envelope p base W next d b z := by
  induction d generalizing b with
  | zero => exact hb b
  | succ d ih =>
    intro z hz
    simp only [envelope]
    split
    · exact hb b z hz
    · refine sum_nonneg fun n hn => sum_nonneg fun v hv =>
        mul_nonneg (hw b z hz n hn v hv) (prod_nonneg fun i _ => ?_)
      exact ih _ (v i) (Carrier.mem_tuples.mp (Carrier.mem_fiber.mp hv).1 i)

theorem envelope_bound {p : ℕ} {μ : ℝ} {base X : coefficientData}
    {W : kernelData} {next : orderShift} (hμ : 0 < μ) (hu : μ ≤ 1)
    (hb : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ base b z)
    (hw : ∀ b, ∀ z ∈ Carrier.pairs p, ∀ n ∈ Icc 2 z.1,
      ∀ v ∈ Carrier.fiber p n z.1 z.2, 0 ≤ W b z n v)
    (hx : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ X b z)
    (h₁ : ∀ b, ∀ z ∈ Carrier.pairs p, z.1 = 1 → X b z ≤ base b z)
    (hstep : ∀ b, ∀ z ∈ Carrier.pairs p, 2 ≤ z.1 →
      X b z ≤ μ⁻¹^inverseLoss z.2 *
        componentMass p z.1 z.2 (productMass (W b z) (X (next b z))))
    (d b : ℕ) : ∀ z ∈ Carrier.pairs p, z.1 ≤ d+1 →
      X b z ≤ envelope p base W next d b z * μ⁻¹^spent z.1 z.2 := by
  have hbase (b : ℕ) (z) (hz : z ∈ Carrier.pairs p) (hj : z.1 ≤ 1) :
      X b z ≤ base b z * μ⁻¹^spent z.1 z.2 := by
    have hj' := hj.antisymm (Carrier.mem_pairs.mp hz).1
    have he : spent z.1 z.2 = 0 := by unfold spent; split <;> omega
    rw [he,pow_zero,mul_one]
    exact h₁ b z hz hj'
  induction d generalizing b with
  | zero => exact hbase b
  | succ d ih =>
    intro z hz hj
    simp only [envelope]
    split
    · rename_i h
      exact hbase b z hz h
    · rename_i h
      have ha := envelope_nonneg next hb hw d (next b z)
      have hc := component_bound hμ hu (hw b z hz) ha (hx (next b z))
        (fun u hu hlt => ih (next b z) u hu (by omega))
      exact (hstep b z hz (by omega)).trans
        (hc.2 (Carrier.mem_harmonics.mp (Carrier.mem_pairs.mp hz).2.2).1)

theorem split_power {μ : ℝ} {j : ℕ} {k : ℤ} (hμ : 0 < μ) (hu : μ ≤ 1) :
    μ⁻¹^spent j k ≤ μ⁻¹^(j-1) ∧ (2 ≤ |k| → μ⁻¹^spent j k = μ⁻¹^(j-2)) := by
  constructor
  · exact pow_le_pow_right₀ ((one_le_inv₀ hμ).mpr hu) (by unfold spent; split <;> omega)
  · intro h
    rw [spent,ite_eq_right (by omega : |k| ≠ 1)]

/-- The potential coefficient estimate uses no inverse. -/
theorem potential_bound {p j : ℕ} {k : ℤ} {μ : ℝ} {A X : ℕ × ℤ → ℝ}
    {W M : wordCost} (hμ : 0 < μ) (hu : μ ≤ 1)
    (hW : ∀ n ∈ Icc 2 j, ∀ v ∈ Carrier.fiber p n j k, 0 ≤ W n v)
    (hM : ∀ n ∈ Icc 2 j, ∀ v ∈ Carrier.fiber p n j k,
      M n v ≤ W n v * ∏ i, X (v i))
    (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hXA : ∀ z ∈ Carrier.pairs p, z.1 < j → X z ≤ A z * μ⁻¹^spent z.1 z.2) :
    componentMass p j k M ≤ componentMass p j k (productMass W A) * μ⁻¹^(j-2) :=
  le_trans (sum_le_sum fun n hn => sum_le_sum fun v hv => hM n hn v hv)
    (component_bound hμ hu hW hA hX hXA).1
end GsqgSingular.PacketBudget
