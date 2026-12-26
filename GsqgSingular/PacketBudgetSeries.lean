/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetFiber
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-!
# Identification of the multilinear series with its amplitude expansion

The target can be any fixed Banach space of coefficients. The series
is regrouped using an actual summable array of norms.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

theorem table_summable {a : ℕ → ℕ → ℝ} {p : ℕ} {μ B : ℝ}
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (ha : ∀ n j, 0 ≤ a n j) (hd : inDegrees p a)
    (hs : Summable (fun j => μ^j * weighted B (column a) j)) :
    Summable (fun x : ℕ × ℕ => μ^x.2 * weighted B (a x.1) x.2) := by
  let f (x : ℕ × ℕ) := μ^x.1 * weighted B (a x.2) x.1
  have h₀ : 0 ≤ f := by
    intro x
    have := ha x.2 x.1
    change 0 ≤ f x
    unfold f weighted
    positivity
  have hz (j n : ℕ) (hn : n ∉ range (j+1)) : f (j,n) = 0 := by
    have hx : a n j = 0 := by
      by_contra h
      have := (hd n j h).1
      exact hn (mem_range.mpr (by omega))
    simp [f,weighted,hx]
  suffices Summable f from this.prod_symm
  refine (summable_prod_of_nonneg h₀).mpr ⟨fun j => summable_of_ne_finset_zero (hz j),?_⟩
  refine hs.congr fun j => ?_
  rw [tsum_eq_sum (hz j)]
  simp only [f,weighted,column,mul_sum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev wordValue (E : Type*) := (n : ℕ) → Carrier.Word n → E

def block (p : ℕ) (U : wordValue E) (n j : ℕ) : E :=
  ∑ v ∈ (Carrier.tuples p (n+2)).filter (fun v => Carrier.degree v = j), U (n+2) v

def coefficient (p : ℕ) (U : wordValue E) (j : ℕ) : E :=
  ∑ n ∈ range (j+1), block p U n j

def evaluate (p : ℕ) (U : wordValue E) (r : ℝ) (n : ℕ) : E :=
  ∑ v ∈ Carrier.tuples p (n+2), r^Carrier.degree v • U (n+2) v

omit [NormedSpace ℝ E] in
theorem block_norm {M : wordCost} {U : wordValue E} {p : ℕ}
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, ‖U n v‖ ≤ M n v) (n j : ℕ) :
    ‖block p U n j‖ ≤ wordMass p M n j :=
  (norm_sum_le _ _).trans (sum_le_sum fun v hv => hM _ (by omega) v (mem_filter.mp hv).1)

omit [NormedSpace ℝ E] in
theorem coefficient_norm {M : wordCost} {U : wordValue E} {p : ℕ}
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, ‖U n v‖ ≤ M n v) (j : ℕ) :
    ‖coefficient p U j‖ ≤ column (wordMass p M) j :=
  (norm_sum_le _ _).trans (sum_le_sum fun n _ => block_norm hM n j)

theorem value_weight {r μ B A : ℝ} {x : E} (hμ : 0 ≤ μ) (hB : 0 ≤ B)
    (hr : |r| ≤ B*μ) (hx : ‖x‖ ≤ A) (j : ℕ) :
    ‖r^j • x‖ ≤ μ^j * ((1+(j:ℝ))*B^j * A) := by
  have hA := (norm_nonneg _).trans hx
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hr j) hx (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow]
  linarith only [show 0 ≤ (j:ℝ) * (B^j * μ^j * A) by positivity]

omit [NormedSpace ℝ E] in
theorem block_support {p n j : ℕ} (U : wordValue E)
    (h : ¬(n+2 ≤ j ∧ j ≤ p*(n+2))) : block p U n j = 0 := by
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨ht,rfl⟩ := mem_filter.mp hv
  exact (h (Carrier.tuple_degrees ht)).elim

theorem block_evaluate (p : ℕ) (U : wordValue E) (r : ℝ) (n : ℕ) :
    ∑' j, r^j • block p U n j = evaluate p U r n := by
  have ht : ∀ v ∈ Carrier.tuples p (n+2), Carrier.degree v ∈ range (p*(n+2)+1) :=
    fun _ hv => mem_range.mpr (Nat.lt_succ_of_le (Carrier.tuple_degrees hv).2)
  rw [tsum_eq_sum (s := range (p*(n+2)+1))]
  · rw [evaluate,← sum_fiberwise_of_maps_to ht (fun v => r^Carrier.degree v • U (n+2) v)]
    refine sum_congr rfl fun j _ => ?_
    rw [block,smul_sum]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  · intro j hj
    rw [mem_range] at hj
    rw [block_support U (by omega),smul_zero]

theorem block_coefficient (p : ℕ) (U : wordValue E) (r : ℝ) (j : ℕ) :
    ∑' n, r^j • block p U n j = r^j • coefficient p U j := by
  rw [tsum_eq_sum (s := range (j+1))]
  · rw [coefficient,smul_sum]
  · intro n hn
    rw [mem_range] at hn
    rw [block_support U (by omega),smul_zero]

omit [NormedSpace ℝ E] in
theorem block_shell (p : ℕ) (M : wordValue E) (n j : ℕ) :
    block p M n j = ∑ k ∈ Carrier.shell j,
      ∑ v ∈ Carrier.fiber p (n+2) j k, M (n+2) v := by
  let s := (Carrier.tuples p (n+2)).filter (fun v => Carrier.degree v = j)
  have ht : ∀ v ∈ s, Carrier.freq v ∈ Carrier.shell j := by
    intro v hv
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hv
    rw [← h₁]
    exact Carrier.tuple_shell h₀
  change (∑ v ∈ s, M (n+2) v) = _
  rw [← sum_fiberwise_of_maps_to ht]
  exact sum_congr rfl fun k _ => by simp only [s,Carrier.fiber,filter_filter]

omit [NormedSpace ℝ E] in
theorem coefficient_shell (p j : ℕ) (M : wordValue E) :
    coefficient p M j = ∑ k ∈ Carrier.shell j, ∑ n ∈ Icc 2 j, ∑ v ∈ Carrier.fiber p n j k, M n v := by
  simp_rw [coefficient,block_shell]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => Eq.symm (sum_arity j
    (fun n => ∑ v ∈ Carrier.fiber p n j k, M n v) ?_)
  intro n hn
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨ht,hd,_⟩ := Carrier.mem_fiber.mp hv
  exact (hn.not_ge ((Carrier.tuple_degrees ht).1.trans_eq hd)).elim

variable [CompleteSpace E]

theorem potential_series {p : ℕ} {B μ r : ℝ} {M : wordCost} {U : wordValue E}
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : |r| ≤ B*μ)
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, ‖U n v‖ ≤ M n v)
    (hs : Summable (fun j => μ^j * weighted B (column (wordMass p M)) j)) :
    Summable (evaluate p U r) ∧ Summable (fun j => r^j • coefficient p U j) ∧
    ∑' n, evaluate p U r n = ∑' j, r^j • coefficient p U j := by
  let f (n j : ℕ) := r^j • block p U n j
  have hn (n j : ℕ) := (norm_nonneg _).trans (block_norm hM n j)
  have ht := table_summable hμ hB hn (wordMass_support p M) hs
  have hw : Summable (Function.uncurry f) :=
    Summable.of_norm_bounded ht fun x =>
      value_weight hμ hB hr (block_norm hM x.1 x.2) x.2
  have h₁ (n : ℕ) : ∑' j, f n j = evaluate p U r n := block_evaluate _ _ _ _
  have h₂ (j : ℕ) : ∑' n, f n j = r^j • coefficient p U j := block_coefficient _ _ _ _
  refine ⟨hw.prod.congr h₁,hw.prod_symm.prod.congr h₂,?_⟩
  exact (tsum_congr (fun n => (h₁ n).symm)).trans
    (hw.tsum_comm.symm.trans (tsum_congr h₂))

/-- A quantitative remainder after evaluating the full multilinear
potential and subtracting its finite Taylor polynomial. -/
theorem potential_remainder {p m : ℕ} {M : wordCost} {X : ℕ × ℤ → ℝ}
    {U : wordValue E} {B L C T : ℝ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hs : T*L^(-40:ℝ) ≤ 1/2)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hU : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, ‖U n v‖ ≤ M n v)
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n,
      M n v ≤ C * ((n:ℝ)+1)^m * ∏ i, X (v i))
    (hsmall : ∑ z ∈ Carrier.pairs p, (B*L^(-40:ℝ))^z.1 * X z ≤ T*L^(-40:ℝ))
    {r : ℝ} (hr₀ : |r| ≤ L^(-78:ℝ)) :
    Summable (evaluate p U r) ∧ Summable (fun j => r^j • coefficient p U j) ∧
    (∑' n, evaluate p U r n) = ∑' j, r^j • coefficient p U j ∧
    ‖(∑' n, evaluate p U r n) - ∑ j ∈ range (p+1), r^j • coefficient p U j‖ ≤
      majorant p m C T * r^2 * L^defect p := by
  have hB' := zero_le_one.trans hB
  have hμ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40:ℝ)).le
  have hr := (hr₀.trans (Real.rpow_le_rpow_of_exponent_le hL
    (by norm_num : (-78:ℝ) ≤ -40))).trans (le_mul_of_one_le_left hμ hB)
  have h₀ (n) (hn : 2 ≤ n) (v) (hv : v ∈ Carrier.tuples p n) :=
    (norm_nonneg _).trans (hU n hn v hv)
  have h₁ := (regroup hμ hB' hC hT hs (wordMass_nonneg h₀) (wordMass_support p M)
    (word_row_bound hμ hB' hC hX hM hsmall)).1
  obtain ⟨hu,hc,he⟩ := potential_series hμ hB' hr hU h₁
  obtain ⟨ht,hv⟩ := word_defect hL hp hB' hC hT hs hX h₀ hM hsmall (abs_nonneg _) hr₀
  refine ⟨hu,hc,he,?_⟩
  rw [he,← hc.sum_add_tsum_nat_add (p+1),add_sub_cancel_left]
  rw [sq_abs] at hv
  have hb (i : ℕ) := value_weight (abs_nonneg r) hB'
    (le_mul_of_one_le_left (abs_nonneg r) hB) (coefficient_norm hU (i+(p+1))) (i+(p+1))
  have hg := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ht
  exact (norm_tsum_le_tsum_norm hg).trans ((hg.tsum_le_tsum hb ht).trans hv)
end GsqgSingular.PacketBudget
