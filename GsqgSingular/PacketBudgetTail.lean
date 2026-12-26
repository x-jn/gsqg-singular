/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetRecurrence

@[expose] public section

/-!
# The two harmonic tails and the primitive at the initial trace

The degree-two fundamental is absent for the actual carrier shell.
The factor 1+j pays also for a derivative in log amplitude.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

def finiteCost (d p : ℕ) (B : ℝ) (C : ℕ → ℝ) :=
  ∑ j ∈ Icc d p, weighted B C j

theorem finiteCost_nonneg {p d : ℕ} {B : ℝ} {C : ℕ → ℝ} (hB : 0 ≤ B)
    (hC : ∀ j ∈ Icc d p, 0 ≤ C j) : 0 ≤ finiteCost d p B C :=
  sum_nonneg fun j hj => mul_nonneg (by positivity) (hC j hj)

theorem finite_power_bound {d p t : ℕ} {C A : ℕ → ℝ} {B r μ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hr : 0 ≤ r) (hu : r ≤ μ)
    (hC : ∀ j ∈ Icc d p, 0 ≤ C j)
    (ha : ∀ j ∈ Icc d p, A j ≤ C j * μ⁻¹^(j-d+t)) :
    finiteCost d p (B*r) A ≤ finiteCost d p B C * μ⁻¹^t * r^d := by
  have h₀ : r*μ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hμ).mpr hu
  rw [finiteCost,finiteCost,sum_mul,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hc := hC j hj
  unfold weighted
  refine (mul_le_mul_of_nonneg_left (ha j hj) (by positivity)).trans ?_
  have h₁ : (r*μ⁻¹)^(j-d) ≤ 1 := pow_le_one₀ (by positivity) h₀
  have he : r^j = r^d * r^(j-d) := by
    rw [← pow_add,Nat.add_sub_of_le (mem_Icc.mp hj).1]
  calc
    _ = ((1+(j:ℝ))*B^j * C j * μ⁻¹^t * r^d) * (r*μ⁻¹)^(j-d) := by
      rw [mul_pow,pow_add,mul_pow,he]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁

def firstMass (X : ℕ × ℤ → ℝ) (j : ℕ) :=
  ∑ k ∈ (Carrier.harmonics j).filter (fun k => |k| = 1), X (j,k)

def upperMass (X : ℕ × ℤ → ℝ) (j : ℕ) :=
  ∑ k ∈ (Carrier.harmonics j).filter (fun k => |k| ≠ 1), X (j,k)

theorem firstMass_two (X : ℕ × ℤ → ℝ) : firstMass X 2 = 0 := by
  unfold firstMass
  rw [Carrier.harmonics_two]
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨hm,hv⟩ := mem_filter.mp hk
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl <;> norm_num at hv

theorem firstMass_start (X : ℕ × ℤ → ℝ) (B : ℝ) (p : ℕ) :
    finiteCost 2 p B (firstMass X) = finiteCost 3 p B (firstMass X) := by
  symm
  apply sum_subset (Icc_subset_Icc (by decide) le_rfl)
  intro j hj hn
  rw [mem_Icc] at hj hn
  have he : j = 2 := by omega
  rw [he,weighted,firstMass_two,mul_zero]

theorem split_tail {p : ℕ} {A X : ℕ × ℤ → ℝ} {B r μ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hr : 0 ≤ r) (hu : r ≤ μ)
    (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z)
    (h : ∀ z ∈ Carrier.pairs p, X z ≤ A z * μ⁻¹^spent z.1 z.2) :
    finiteCost 2 p (B*r) (upperMass X) ≤ finiteCost 2 p B (upperMass A) * r^2 ∧
    finiteCost 2 p (B*r) (firstMass X) ≤ finiteCost 3 p B (firstMass A) * μ⁻¹^2 * r^3 := by
  have hm {d j : ℕ} {k : ℤ} (hd : 1 ≤ d) (hj : j ∈ Icc d p)
      (hk : k ∈ Carrier.harmonics j) : (j,k) ∈ Carrier.pairs p :=
    Carrier.mem_pairs.mpr ⟨hd.trans (mem_Icc.mp hj).1,(mem_Icc.mp hj).2,hk⟩
  constructor
  · have h₀ (j) (hj : j ∈ Icc 2 p) : 0 ≤ upperMass A j :=
      sum_nonneg fun _ hk => hA _ (hm (by decide) hj (mem_filter.mp hk).1)
    have h₁ (j) (hj : j ∈ Icc 2 p) :
        upperMass X j ≤ upperMass A j * μ⁻¹^(j-2+0) := by
      rw [upperMass,upperMass,sum_mul]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hv,hk'⟩ := mem_filter.mp hk
      simpa only [spent,ite_eq_right hk',Nat.add_zero] using h _ (hm (by decide) hj hv)
    simpa only [pow_zero,mul_one] using finite_power_bound hB hμ hr hu h₀ h₁
  · rw [firstMass_start]
    refine finite_power_bound hB hμ hr hu ?_ ?_
    · intro j hj
      exact sum_nonneg fun _ hk => hA _ (hm (by decide) hj (mem_filter.mp hk).1)
    · intro j hj
      rw [firstMass,firstMass,sum_mul]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hv,hk'⟩ := mem_filter.mp hk
      have he : j-3+2 = j-1 := by
        have := (mem_Icc.mp hj).1
        omega
      simpa only [spent,ite_eq_left hk',he] using h _ (hm (by decide) hj hv)

theorem primitive_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) {j : ℕ} (hj : 1 ≤ j) (U : E) :
    μ * ‖(lam/((j:ℝ)*(lam*μ))) • U‖ ≤ ‖U‖ := by
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ := zero_lt_one.trans_le hp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (by field_simp; exact hp)

theorem inverse_room {L r : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    let μ := L^(-40:ℝ)
    μ⁻¹ * (r^2 + μ⁻¹^2*r^3) ≤ r * (L^(-38:ℝ) + L^(-36:ℝ)) := by
  intro μ
  have hp := zero_lt_one.trans_le hL
  have hμ : 0 < μ := Real.rpow_pos_of_pos hp _
  have hx : r/μ ≤ L^(-38:ℝ) := (ratio_bound hL hr₀).1
  have hy : (r/μ)^2 * μ⁻¹ ≤ L^(-36:ℝ) := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hx _) (inv_pos.mpr hμ).le).trans_eq ?_
    unfold μ
    rw [← Real.rpow_two,← Real.rpow_mul hp.le,← Real.rpow_neg hp.le,
      ← Real.rpow_add hp,show (-38:ℝ)*2 + -(-40) = -36 by norm_num]
  rw [div_eq_mul_inv] at hx hy
  linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hr]

/-- Take the supremum for each coefficient first, then sum. No time
at which the maximum is attained is required. -/
theorem sup_finite {I T : Type*} [Nonempty T] (s : Finset I)
    {r : T → ℝ} {f : I → T → ℝ} {C : I → ℝ}
    {d : ℕ} (hr : ∀ t, 0 < r t)
    (h : ∀ i ∈ s, ∀ t, f i t ≤ C i * r t ^ d) :
    (∀ i ∈ s, BddAbove (Set.range fun t => f i t / r t^d)) ∧
    ∑ i ∈ s, (⨆ t, f i t / r t^d) ≤ ∑ i ∈ s, C i := by
  have hh (i) (hi : i ∈ s) (t) : f i t / r t^d ≤ C i :=
    (div_le_iff₀ (pow_pos (hr t) d)).mpr (h i hi t)
  refine ⟨fun i hi => ⟨C i,?_⟩,sum_le_sum fun i hi => ciSup_le (hh i hi)⟩
  rintro _ ⟨t,rfl⟩
  exact hh i hi t
end GsqgSingular.PacketBudget
