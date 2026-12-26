/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWave
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Separate time suprema in the finite graph tail

The harmonic-dependent inverse loss yields a factor μ⁻² multiplied by
the largest amplitude, hence the extra L² on the late window. On the
early window this multiplier is at most one.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter StripTimes

variable {I : Type*} [Nonempty I] {u : I → ℝ} {p j : ℕ}
    {B μ R L c : ℝ} {X A : ℕ × ℤ → ℝ}

def finitePeak (u : I → ℝ) (X : ℕ × ℤ → ℝ) (z : ℕ × ℤ) :=
  ⨆ s : I, (u s)^(z.1-2) * X z

theorem finitePeak_bound (hu : ∀ s, 0 < u s) (hm : ∀ s, u s ≤ R)
    {z : ℕ × ℤ} (hx : 0 ≤ X z) :
    BddAbove (Set.range fun s => (u s)^(z.1-2) * X z) ∧
      0 ≤ finitePeak u X z ∧ finitePeak u X z ≤ R^(z.1-2) * X z := by
  have h (s) := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hu s).le (hm s) (z.1-2)) hx
  have hd : BddAbove (Set.range fun s => (u s)^(z.1-2)*X z) := ⟨R^(z.1-2) * X z, by
    rintro _ ⟨s,rfl⟩
    exact h s⟩
  obtain ⟨s⟩ := ‹Nonempty I›
  exact ⟨hd,(mul_nonneg (pow_nonneg (hu s).le _) hx).trans (le_ciSup hd s),ciSup_le h⟩

theorem finitePeak_row (hB : 0 ≤ B) (hu : ∀ s, 0 < u s) (hm : ∀ s, u s ≤ R)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (S : ℕ → Finset ℤ) (hS : ∀ j, S j ⊆ Carrier.harmonics j) :
    finiteCost 2 p B (fun j => ∑ k ∈ S j, finitePeak u X (j,k)) * R^2 ≤
      finiteCost 2 p (B*R) (fun j => ∑ k ∈ S j, X (j,k)) := by
  rw [finiteCost,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hb (k : ℤ) (hk : k ∈ S j) : 0 ≤ X (j,k) := hX _
    (Carrier.mem_pairs.mpr ⟨by have := (mem_Icc.mp hj).1; simp; omega,
      (mem_Icc.mp hj).2,hS j hk⟩)
  have h₀ : ∑ k ∈ S j, finitePeak u X (j,k) ≤ R^(j-2)*∑ k ∈ S j, X (j,k) := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => (finitePeak_bound hu hm (hb k hk)).2.2
  unfold weighted
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (1+(j:ℝ))*B^j))
    (sq_nonneg R)).trans_eq ?_
  have he : R^j = R^(j-2) * R^2 := by
    rw [← pow_add,Nat.sub_add_cancel (mem_Icc.mp hj).1]
  rw [mul_pow,he]
  ring

theorem finite_peak (hB : 0 ≤ B) (hu : ∀ s, 0 < u s) (hm : ∀ s, u s ≤ R)
    (hR : 0 < R) (hμ : 0 < μ) (hr : R ≤ μ)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z) (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z)
    (h : ∀ z ∈ Carrier.pairs p, X z ≤ A z * μ⁻¹^spent z.1 z.2) :
    finiteCost 2 p B (upperMass (finitePeak u X)) ≤ finiteCost 2 p B (upperMass A) ∧
    finiteCost 2 p B (firstMass (finitePeak u X)) ≤
      finiteCost 3 p B (firstMass A) * μ⁻¹^2 * R := by
  obtain ⟨h₀,h₁⟩ := split_tail hB hμ hR.le hr hA h
  have hp : 0 < R^2 := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp
    exact (finitePeak_row hB hu hm hX
      (fun j => (Carrier.harmonics j).filter (fun k => |k| ≠ 1))
      (fun _ => filter_subset _ _)).trans h₀
  · apply le_of_mul_le_mul_right _ hp
    refine ((finitePeak_row hB hu hm hX
      (fun j => (Carrier.harmonics j).filter (fun k => |k| = 1))
      (fun _ => filter_subset _ _)).trans h₁).trans_eq ?_
    ring

theorem late_peak_cost (hL : 0 < L) : (L^(-40:ℝ))⁻¹^2 * L^(-78:ℝ) = L^2 := by
  rw [← Real.rpow_neg hL.le,← Real.rpow_two,← Real.rpow_mul hL.le,
    ← Real.rpow_add hL,show -(-40:ℝ)*2 + -78 = 2 by norm_num,Real.rpow_two]

theorem early_peak_cost (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, (nextScale l^(-40:ℝ))⁻¹^2 * edge c l ≤ 1 := by
  filter_upwards [tendsto_next.eventually_gt_atTop 0,linear_decay hc 1,
    (polynomial_little_o 2 zero_lt_one).def zero_lt_one] with l hl he h
  have h₀ := q_pos l
  rw [Real.rpow_one] at he
  rw [Real.rpow_one,one_mul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg h₀.le,Real.rpow_two] at h
  rw [edge,start,← mul_assoc,late_peak_cost hl]
  refine ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans he).trans ?_
  have he₁ : epsilon l ≤ 1 := by
    rw [epsilon,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.rpow_nonneg hl.le _)
  exact pow_le_one₀ (epsilon_pos l).le he₁

theorem finite_graph_peaks {ε α ω ρ : ℝ} {a m : ℕ} {φ : ℝ → ℝ}
    {Z : Carrier.Coeff} {D : coefficientData}
    (H : Carrier.Region α ε ω φ) (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ D b z * μ⁻¹^spent z.1 z.2)
    (hB : 0 ≤ B) (hu : ∀ s, 0 < u s) (hm : ∀ s, u s ≤ R)
    (hR : 0 < R) (hμ : 0 < μ) (hr : R ≤ μ) :
    let X := spaceWeight ρ a (amplitudeSize ε Z m)
    let A := spaceWeight ρ a (D m)
    (∀ z ∈ Carrier.pairs p, BddAbove (Set.range fun s => (u s)^(z.1-2)*X z)) ∧
    finiteCost 2 p B (upperMass (finitePeak u X)) ≤ finiteCost 2 p B (upperMass A) ∧
    finiteCost 2 p B (firstMass (finitePeak u X)) ≤
      finiteCost 3 p B (firstMass A) * μ⁻¹^2 * R := by
  intro X A
  have hx (z : ℕ × ℤ) : 0 ≤ X z := mul_nonneg (spatial_nonneg _ _ _)
    ((hZ z.1 z.2).size_nonneg H.small H.upper)
  refine ⟨fun z _ => (finitePeak_bound hu hm (hx z)).1,
    finite_peak hB hu hm hR hμ hr (fun z _ => hx z)
      (fun z hz => mul_nonneg (spatial_nonneg _ _ _) (hD m z hz)) ?_⟩
  intro z hz
  have ht := Carrier.size_mono H.small H.upper (hZ z.1 z.2) (Nat.le_succ m)
  exact (mul_le_mul_of_nonneg_left (ht.trans (hsize m z hz)) (spatial_nonneg ρ a z.2)).trans_eq
    (mul_assoc _ _ _).symm

end GsqgSingular.PacketBudget
