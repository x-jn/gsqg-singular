/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSeries
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Uniform lower radius from marked derivatives

An assignment is a choice for each derivative of either an input
or the exterior coefficient. Repeated hits do not cost additional
high-order factors. The number of assignments is polynomial in
arity for fixed order. The lower threshold depends only on the
first-order bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

abbrev marks (m n : ℕ) := Fin m → Option (Fin n)

def hit {m n : ℕ} (σ : marks m n) : Finset (Fin n) :=
  univ.filter (fun i => some i ∈ univ.image σ)

theorem hit_card {m n : ℕ} (σ : marks m n) : (hit σ).card ≤ m := by
  have h : (hit σ).image some ⊆ univ.image σ := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  have hc := (card_le_card h).trans card_image_le
  rwa [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin] at hc

theorem marked_product {m n : ℕ} (σ : marks m n) {X Y D : Fin n → ℝ} {H : ℝ}
    (hH : 1 ≤ H) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hd : ∀ i, 0 ≤ D i) (hl : ∀ i, X i ≤ D i) (hh : ∀ i, Y i ≤ H * D i) :
    (∏ i, if i ∈ hit σ then Y i else X i) ≤ H^m * ∏ i, D i := by
  calc
    _ ≤ ∏ i, (if i ∈ hit σ then H else 1) * D i := by
      apply Finset.prod_le_prod₀
      · intro i _
        split
        · exact hy i
        · exact hx i
      · intro i _
        split
        · exact hh i
        · simpa only [one_mul] using hl i
    _ = H^(hit σ).card * ∏ i, D i := by rw [prod_mul_distrib,prod_ite_mem_eq,prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH (hit_card σ))
      (prod_nonneg fun i _ => hd i)

def markedTerms {n : ℕ} (m : ℕ) (X Y : ℕ × ℤ → ℝ) (v : Carrier.Word n) :=
  ∑ σ : marks m n, ∏ i, if i ∈ hit σ then Y (v i) else X (v i)

theorem markedTerms_bound {p n : ℕ} {v : Carrier.Word n} (hv : v ∈ Carrier.tuples p n)
    (m : ℕ) {X Y D : ℕ × ℤ → ℝ} {H : ℝ} (hH : 1 ≤ H)
    (hx : ∀ z ∈ Carrier.pairs p, 0 ≤ X z) (hy : ∀ z ∈ Carrier.pairs p, 0 ≤ Y z)
    (hd : ∀ z ∈ Carrier.pairs p, 0 ≤ D z)
    (hl : ∀ z ∈ Carrier.pairs p, X z ≤ D z) (hh : ∀ z ∈ Carrier.pairs p, Y z ≤ H * D z) :
    markedTerms m X Y v ≤ ((n:ℝ)+1)^m * (H^m * ∏ i, D (v i)) := by
  have hm := Carrier.mem_tuples.mp hv
  calc
    _ ≤ ∑ _ : marks m n, H^m * ∏ i, D (v i) := sum_le_sum fun σ _ =>
      marked_product σ hH (fun i => hx _ (hm i)) (fun i => hy _ (hm i))
        (fun i => hd _ (hm i)) (fun i => hl _ (hm i)) (fun i => hh _ (hm i))
    _ = _ := by simp [marks,Fintype.card_option]

def inputRadius (p : ℕ) (B : ℝ) (A : ℕ × ℤ → ℝ) :=
  ∑ z ∈ Carrier.pairs p, B^z.1 * A z

def inputEnvelope (A : ℕ × ℤ → ℝ) (μ : ℝ) (z : ℕ × ℤ) :=
  A z * μ⁻¹^(z.1-1)

theorem threshold (T : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ T * L^(-40:ℝ) ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop 1, power_small T
    (by norm_num : (-40:ℝ)<0) (by norm_num : (0:ℝ)<1/2)] with L hL h
  rw [Real.rpow_zero,mul_one] at h
  exact ⟨hL,h⟩

theorem marked_word_bound {p n m : ℕ} {X Y D : ℕ × ℤ → ℝ} {H C : ℝ}
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hx : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hy : ∀ z ∈ Carrier.pairs p, 0 ≤ Y z) (hd : ∀ z ∈ Carrier.pairs p, 0 ≤ D z)
    (hl : ∀ z ∈ Carrier.pairs p, X z ≤ D z) (hh : ∀ z ∈ Carrier.pairs p, Y z ≤ H * D z)
    {v : Carrier.Word n} (hv : v ∈ Carrier.tuples p n) :
    C * ((n:ℝ)+1)^m * markedTerms m X Y v ≤
      (C*H^m) * ((n:ℝ)+1)^(2*m) * ∏ i, D (v i) := by
  refine (mul_le_mul_of_nonneg_left (markedTerms_bound hv m hH hx hy hd hl hh)
    (by positivity : 0 ≤ C * ((n:ℝ)+1)^m)).trans_eq ?_
  rw [two_mul,pow_add]
  ring

/-- Choose the radius before the order m, the higher derivative bound
H, the prefactor C and the Banach space in which the series is evaluated. -/
theorem all_order_potential {p : ℕ} {B : ℝ} {A : ℕ × ℤ → ℝ} (hp : 1 ≤ p)
    (hB : 1 ≤ B) (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z) :
    ∀ᶠ L : ℝ in atTop,
      let D := inputEnvelope A (L^(-40:ℝ))
      ∀ (m : ℕ) (C H : ℝ) (X Y : ℕ × ℤ → ℝ)
        (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (U : wordValue E),
      0 ≤ C → 1 ≤ H →
      (∀ z ∈ Carrier.pairs p, 0 ≤ X z) → (∀ z ∈ Carrier.pairs p, 0 ≤ Y z) →
      (∀ z ∈ Carrier.pairs p, X z ≤ D z) → (∀ z ∈ Carrier.pairs p, Y z ≤ H * D z) →
      (∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n,
        ‖U n v‖ ≤ C * ((n:ℝ)+1)^m * markedTerms m X Y v) →
      ∀ r : ℝ, |r| ≤ L^(-78:ℝ) →
        Summable (evaluate p U r) ∧ Summable (fun j => r^j • coefficient p U j) ∧
        (∑' n, evaluate p U r n) = ∑' j, r^j • coefficient p U j ∧
        ‖(∑' n, evaluate p U r n) - ∑ j ∈ range (p+1), r^j • coefficient p U j‖ ≤
          majorant p (2*m) (C*H^m) (inputRadius p B A) * r^2 * L^defect p := by
  filter_upwards [threshold (inputRadius p B A)] with L h
  intro D m C H X Y E inst₁ inst₂ inst₃ U hC hH hx hy hl hh hu r hr
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le h.1) (-40:ℝ)
  have hB' := zero_le_one.trans hB
  have hD (z) (hz : z ∈ Carrier.pairs p) : 0 ≤ D z :=
    mul_nonneg (hA z hz) (by positivity)
  have hT : 0 ≤ inputRadius p B A := sum_nonneg fun z hz =>
    mul_nonneg (by positivity) (hA z hz)
  have hsmall : ∑ z ∈ Carrier.pairs p, (B*L^(-40:ℝ))^z.1 * D z ≤
      inputRadius p B A * L^(-40:ℝ) :=
    pair_input (A := A) hμ hB' (fun _ _ => le_rfl)
  let M : wordCost := fun n v => ‖U n v‖
  have hM (n : ℕ) (hn : 2 ≤ n) (v) (hv : v ∈ Carrier.tuples p n) :=
    (hu n hn v hv).trans (marked_word_bound hH hC hx hy hD hl hh hv)
  have hH' := zero_le_one.trans hH
  exact potential_remainder (M := M) h.1 hp hB (by positivity) hT h.2 hD
    (fun _ _ _ _ => le_rfl) hM hsmall hr
end GsqgSingular.PacketBudget
