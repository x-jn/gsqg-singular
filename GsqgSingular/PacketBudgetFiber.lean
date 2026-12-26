/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWords

@[expose] public section

/-!
# The degree induction on the carrier fibers

In the two estimates below only the input bounds at degrees strictly
below j are used. The potential includes the output at frequency zero.
No spectral inverse is assigned to that mode.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

def componentMass (p j : ℕ) (k : ℤ) (M : wordCost) :=
  ∑ n ∈ Icc 2 j, ∑ v ∈ Carrier.fiber p n j k, M n v

def productMass (W : wordCost) (X : ℕ × ℤ → ℝ) : wordCost :=
  fun n v => W n v * ∏ i, X (v i)

theorem sum_arity {A : Type*} [AddCommMonoid A] (j : ℕ) (g : ℕ → A) (hz : ∀ n > j, g n = 0) :
    ∑ n ∈ Icc 2 j, g n = ∑ n ∈ range (j+1), g (n+2) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp_rw [Nat.add_comm 2]
  refine sum_subset (range_mono (Nat.sub_le _ _)) ?_
  intro n _ hn
  rw [mem_range] at hn
  exact hz _ (by omega)

theorem column_eq (p j : ℕ) (M : wordCost) :
    column (wordMass p M) j = ∑ k ∈ Carrier.shell j, componentMass p j k M := by
  simp_rw [column,wordMass_shell]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => Eq.symm (sum_arity j
    (fun n => ∑ v ∈ Carrier.fiber p n j k, M n v) ?_)
  intro n hn
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨ht,hd,_⟩ := Carrier.mem_fiber.mp hv
  exact (hn.not_ge ((Carrier.tuple_degrees ht).1.trans_eq hd)).elim

theorem word_powers {μ : ℝ} {p n j : ℕ} {k : ℤ} {v : Carrier.Word n}
    {X A : ℕ × ℤ → ℝ} (hμ : 0 < μ) (hu : μ ≤ 1)
    (hn : 2 ≤ n) (hv : v ∈ Carrier.fiber p n j k)
    (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hXA : ∀ z ∈ Carrier.pairs p, z.1 < j → X z ≤ A z * μ⁻¹^spent z.1 z.2) :
    (∏ i, X (v i)) ≤ (∏ i, A (v i)) * μ⁻¹^(j-2) ∧
    μ⁻¹^inverseLoss k * ∏ i, X (v i) ≤ (∏ i, A (v i)) * μ⁻¹^spent j k := by
  obtain ⟨ht,hd,hk⟩ := Carrier.mem_fiber.mp hv
  have hm := Carrier.mem_tuples.mp ht
  have hF (i : Fin n) := hXA (v i) (hm i) (Carrier.fiber_lt hv hn i)
  have hp (i : Fin n) := hX (v i) (hm i)
  have ha (i : Fin n) := hA (v i) (hm i)
  have h₀ (i : Fin n) := Carrier.mem_harmonics.mp (Carrier.mem_pairs.mp (hm i)).2.2
  constructor
  · have h₁ : (∑ i, spent (v i).1 (v i).2) + n ≤ j := by
      have h₂ (i : Fin n) (_ : i ∈ univ) : spent (v i).1 (v i).2 + 1 ≤ (v i).1 := by
        have := (Carrier.mem_pairs.mp (hm i)).1
        unfold spent
        split <;> omega
      rw [← hd]
      simpa [sum_add_distrib,Carrier.degree] using sum_le_sum h₂
    have h₃ := Finset.prod_le_prod₀ (s := univ) (fun i _ => hp i) (fun i _ => hF i)
    rw [prod_mul_distrib,prod_pow_eq_pow_sum] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hμ).mpr hu) (by omega)) (prod_nonneg fun i _ => ha i))
  · rw [← hd,← hk]
    exact product_loss_fin (v := v) hμ hu hn (fun i => (h₀ i).1)
      (fun i => (Carrier.mem_shell.mp (h₀ i).2).1) ha hp hF

theorem component_bound {μ : ℝ} {p j : ℕ} {k : ℤ} {W : wordCost}
    {X A : ℕ × ℤ → ℝ} (hμ : 0 < μ) (hu : μ ≤ 1)
    (hW : ∀ n ∈ Icc 2 j, ∀ v ∈ Carrier.fiber p n j k, 0 ≤ W n v)
    (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hXA : ∀ z ∈ Carrier.pairs p, z.1 < j → X z ≤ A z * μ⁻¹^spent z.1 z.2) :
    componentMass p j k (productMass W X) ≤
        componentMass p j k (productMass W A) * μ⁻¹^(j-2) ∧
    (k ≠ 0 → μ⁻¹^inverseLoss k * componentMass p j k (productMass W X) ≤
        componentMass p j k (productMass W A) * μ⁻¹^spent j k) := by
  have hp (n) (hn : n ∈ Icc 2 j) (v) (hv : v ∈ Carrier.fiber p n j k) :=
    word_powers hμ hu (mem_Icc.mp hn).1 hv hA hX hXA
  unfold componentMass
  constructor
  · rw [sum_mul]
    refine sum_le_sum fun n hn => ?_
    rw [sum_mul]
    refine sum_le_sum fun v hv => ?_
    rw [productMass,productMass,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp n hn v hv).1 (hW n hn v hv)
  · intro _
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [productMass,productMass,mul_left_comm,mul_assoc (W n v)]
    exact mul_le_mul_of_nonneg_left (hp n hn v hv).2 (hW n hn v hv)
end GsqgSingular.PacketBudget
