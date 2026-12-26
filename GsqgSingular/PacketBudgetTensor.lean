/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSlope
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Joint first moment of the Fourier shifts

The product bound is obtained first on arbitrary finite sets of signed
frequency tuples, by enlargement to their coordinate boxes. In the
first-moment bound one coordinate is marked before this enlargement.
The argument includes zero amplitudes and does not divide by a product.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped Finset
variable {ι : Type*} [Fintype ι] {G : Grid} {a : ℕ} {K ρ δ B : ℝ}
    {C : ℤ → ℂ} {Y : ι → ℤ → ℝ} {b t : ι → ℝ}

theorem tensor_box {β : Type*} {W : ι → β → ℝ} (hn : ∀ i k, 0 ≤ W i k) (hs : ∀ i, Summable (W i))
    (hb : ∀ i, ∑' k, W i k ≤ b i) (s : Finset (ι → β)) :
    ∑ v ∈ s, ∏ i, W i (v i) ≤ ∏ i, b i := by
  classical
  let S := fun i => s.image fun v => v i
  have hbox : s ⊆ Fintype.piFinset S :=
    fun v hv => Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨v,hv,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hbox
    (fun v _ _ => prod_nonneg fun i _ => hn i (v i))).trans ?_
  rw [← Finset.prod_univ_sum S W]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => hn i k)
    (fun i _ => ((hs i).sum_le_tsum (S i) (fun k _ => hn i k)).trans (hb i))

theorem marked_box (G : Grid) (hn : ∀ i k, 0 ≤ Y i k) (hs : ∀ i, Summable (Y i))
    (hb : ∀ i, ∑' k, Y i k ≤ b i)
    (hm : ∀ i, Summable fun k => |G.freq k| * Y i k)
    (ht : ∀ i, ∑' k, |G.freq k| * Y i k ≤ t i * b i)
    (s : Finset (ι → ℤ)) (j : ι) :
    ∑ v ∈ s, |G.freq (v j)| * ∏ i, Y i (v i) ≤ t j * ∏ i, b i := by
  classical
  let U := fun i k => (if i = j then |G.freq k| else 1) * Y i k
  let A := fun i => (if i = j then t i else 1) * b i
  have hu (i k) : 0 ≤ U i k := mul_nonneg
    (by split <;> positivity) (hn i k)
  have h (i : ι) : Summable (U i) ∧ ∑' k, U i k ≤ A i := by
    by_cases hi : i = j
    · subst i
      simpa [U,A] using And.intro (hm j) (ht j)
    · simpa only [U,A,ite_eq_right hi,one_mul] using And.intro (hs i) (hb i)
  have hv (v : ι → ℤ) : (∏ i, U i (v i)) = |G.freq (v j)| * ∏ i, Y i (v i) := by
    simp only [U,prod_mul_distrib,Fintype.prod_ite_eq']
  have ha : (∏ i, A i) = t j * ∏ i, b i := by
    simp only [A,prod_mul_distrib,Fintype.prod_ite_eq']
  simpa only [hv,ha] using tensor_box hu (fun i => (h i).1) (fun i => (h i).2) s

def shiftMoment (G : Grid) (Y : ι → ℤ → ℝ) (v : ι → ℤ) :=
  (∑ i, |G.freq (v i)|) * ∏ i, Y i (v i)

theorem marked_tensor (G : Grid) (hn : ∀ i k, 0 ≤ Y i k) (hs : ∀ i, Summable (Y i))
    (hb : ∀ i, ∑' k, Y i k ≤ b i)
    (hm : ∀ i, Summable fun k => |G.freq k| * Y i k)
    (ht : ∀ i, ∑' k, |G.freq k| * Y i k ≤ t i * b i) :
    Summable (shiftMoment G Y) ∧
    ∑' v, shiftMoment G Y v ≤ (∑ i, t i) * ∏ i, b i := by
  have h₀ (v) : 0 ≤ shiftMoment G Y v := mul_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun i _ => hn i (v i))
  have h (s : Finset (ι → ℤ)) :
      ∑ v ∈ s, shiftMoment G Y v ≤ (∑ i, t i) * ∏ i, b i := by
    simp only [shiftMoment,sum_mul]
    rw [sum_comm]
    exact sum_le_sum fun i _ => marked_box G hn hs hb hm ht s i
  have hsum := summable_of_sum_le h₀ h
  exact ⟨hsum,hsum.tsum_le_of_sum_le h⟩

def shiftWindows (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (j : ι → ℕ) (i : ι) :=
  windowCost G a K ρ (maskPower C (j i))

theorem joint_moment (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hc : Summable (windowCost G a K ρ C)) (hb : ∑' k, windowCost G a K ρ C k ≤ B)
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B*δ)
    (j : ι → ℕ) :
    let F := shiftMoment G (shiftWindows G a K ρ C j)
    Summable F ∧ ∑' v, F v ≤ ((∑ i, j i : ℕ) : ℝ) * δ * B^(∑ i, j i) := by
  intro F
  let Y := shiftWindows G a K ρ C j
  have h (i) := maskPower_cost hK hρ hc hb (j i)
  have h₁ (i) : Summable (fun k => |G.freq k| * Y i k) ∧
      ∑' k, |G.freq k| * Y i k ≤ ((j i:ℝ)*δ) * B^(j i) := by
    have hm := maskPower_freq hK hρ hδ hc hb hc' hb' (j i)
    simp only [← freqWindow_cost,Y,shiftWindows]
    exact ⟨hm.1,hm.2.trans_eq (by ring)⟩
  obtain ⟨hs,ht⟩ := marked_tensor (Y := Y) (t := fun i => (j i:ℝ)*δ)
    (b := fun i => B^(j i)) G (fun i => windowCost_nonneg _ _ _ _ _)
    (fun i => (h i).1) (fun i => (h i).2) (fun i => (h₁ i).1) (fun i => (h₁ i).2)
  refine ⟨hs,ht.trans_eq ?_⟩
  rw [← sum_mul, Nat.cast_sum,prod_pow_eq_pow_sum]

end GsqgSingular.PacketBudget
