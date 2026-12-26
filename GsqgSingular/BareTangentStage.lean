/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentFinite

@[expose] public section

/-!
# A single nonlinear step and its truncation error

Here L is the starting derivative budget and J a bound on the
cost per unit time, including the amplitude. The same estimate
applies to every diagonal and to the discarded corner of the square.
-/

noncomputable section
open Set Finset
open scoped ContDiff
namespace GsqgSingular.BareTangent
open PV (radius)

def pair (α δ r ν : ℝ) (O : Point →L[ℝ] Point) (F : ℕ → Field) (p : ℕ × ℕ) : Field :=
  ν • interaction α δ r O (F p.1) (F p.2)

def diagonal (α δ r ν : ℝ) (O : Point →L[ℝ] Point) (F : ℕ → Field) (i : ℕ) : Field :=
  ∑ p ∈ antidiagonal i, pair α δ r ν O F p

def discarded (α δ r ν : ℝ) (O : Point →L[ℝ] Point) (F : ℕ → Field) (n : ℕ) : Field :=
  ∑ p ∈ tail n, pair α δ r ν O F p

variable {S : Set Point} {V : Point → Set Point}
variable {α δ r ν P J C A ε h B R : ℝ} {O : Point →L[ℝ] Point}
variable {L n i : ℕ} {F : ℕ → Field}

theorem pair_regular (δ ν : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) {p : ℕ × ℕ}
    (hf : SmoothPeriodic (F p.1)) (hg : SmoothPeriodic (F p.2)) :
    SmoothPeriodic (pair α δ r ν O F p) := by
  have h := interaction_regular δ hb hr hO hf hg
  exact ⟨h.1.const_smul ν, fun x q => by simp only [pair, Pi.smul_apply, h.2 x q]⟩

theorem pair_support (α δ r ν : ℝ) (O : Point →L[ℝ] Point) (F : ℕ → Field) (p : ℕ × ℕ) :
    tsupport (pair α δ r ν O F p) ⊆ tsupport (F p.2) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  refine tsupport_interaction α δ r O (F p.1) (F p.2) (subset_closure ?_)
  by_contra he
  apply hx
  have he : interaction α δ r O (F p.1) (F p.2) x = 0 := not_not.mp he
  simp [pair, he]

theorem diagonal_regular (δ ν : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z)
    (hf : ∀ j ≤ i, SmoothPeriodic (F j)) :
    SmoothPeriodic (diagonal α δ r ν O F i) := by
  refine regular_sum ?_
  intro p hp
  have h := mem_antidiagonal.mp hp
  exact pair_regular _ _ hb hr hO (hf p.1 (by omega)) (hf p.2 (by omega))

theorem diagonal_support (α δ r ν : ℝ) (O : Point →L[ℝ] Point)
    (hc : IsClosed S) (hs : ∀ j ≤ i, tsupport (F j) ⊆ S) :
    tsupport (diagonal α δ r ν O F i) ⊆ S := by
  refine support_sum hc ?_
  intro p hp
  have h := mem_antidiagonal.mp hp
  exact (pair_support _ _ _ _ _ _ _).trans (hs _ (by omega))

theorem full_sum (δ ν : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : ∀ j ≤ n, SmoothPeriodic (F j)) :
    ν • interaction α δ r O (∑ j ∈ range (n+1), F j) (∑ j ∈ range (n+1), F j) =
      (∑ i ∈ range n, diagonal α δ r ν O F i) + discarded α δ r ν O F n := by
  have ht : ∀ j ∈ range (n+1), SmoothPeriodic (F j) :=
    fun _ hj => hf _ (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [interaction_sum δ hb hr hO ht (fun i hi => (ht i hi).1), Finset.smul_sum]
  exact split_grid (pair α δ r ν O F) n

theorem pair_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hP : 0 ≤ P) (hA : C*R ≤ A) (hr : δ*h ≤ r)
    (hB : 0 ≤ B) (hO : ∀ z, radius (O z) = radius z) (he : ExteriorEstimate α C)
    (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^L ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hframe : HasFrame S V δ h B) (hcost : |ν| * price α h B A L ≤ J)
    {k : ℕ} {p : ℕ × ℕ} (hk : 1 ≤ k) (hk₁ : k+p.1 ≤ L) (hk₂ : k+p.2 ≤ L)
    (hf : SmoothPeriodic (F p.1)) (hg : SmoothPeriodic (F p.2)) (hs : tsupport (F p.1) ⊆ S)
    (hF : Bound S V A (L-p.1) (F p.1) (coefficient P p.1))
    (hG : Bound S V A (L-p.2) (F p.2) (coefficient P p.2)) :
    Bound S V A (k-1) (pair α δ r ν O F p) (J * (coefficient P p.1 * coefficient P p.2)) := by
  have hA₀ := (mul_nonneg hC.le hR).trans hA
  have hk' : k ≤ L := by omega
  have h₁ := interaction_bound ha hb hδ hh hR hC (coefficient_nonneg hP _) (coefficient_nonneg hP _)
    hA hr hB hk hO hf hg hs he hv hε
    ((pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε) hk').trans ht) hp hframe
    (hF.lower (by omega)) (hG.lower (by omega))
  have h₂ := interaction_regular δ hb ((mul_pos hδ hh).trans_le hr) hO hf hg
  refine (h₁.smul h₂.1 ν).weaken hA₀ ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (coefficient P p.1)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (price_mono hb hh hB A hk') (abs_nonneg ν)).trans hcost)
    (mul_nonneg (coefficient_nonneg hP _) (coefficient_nonneg hP _))

theorem sum_pairs (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hP : 0 ≤ P) (hA : C*R ≤ A) (hr : δ*h ≤ r)
    (hB : 0 ≤ B) (hO : ∀ z, radius (O z) = radius z) (he : ExteriorEstimate α C)
    (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^L ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hframe : HasFrame S V δ h B) (hcost : |ν| * price α h B A L ≤ J)
    {k : ℕ} (hk : 1 ≤ k) (hkL : k+n ≤ L)
    (hf : ∀ j ≤ n, SmoothPeriodic (F j)) (hs : ∀ j ≤ n, tsupport (F j) ⊆ S)
    (hF : ∀ j ≤ n, Bound S V A (L-j) (F j) (coefficient P j))
    {I : Finset (ℕ × ℕ)} (hI : ∀ p ∈ I, p.1 ≤ n ∧ p.2 ≤ n) :
    Bound S V A (k-1) (∑ p ∈ I, pair α δ r ν O F p)
      (J * ∑ p ∈ I, coefficient P p.1 * coefficient P p.2) := by
  rw [Finset.mul_sum]
  refine bound_sum ?_ ?_
  · intro p h
    obtain ⟨h₁,h₂⟩ := hI p h
    exact (pair_regular δ ν hb ((mul_pos hδ hh).trans_le hr) hO (hf _ h₁) (hf _ h₂)).1
  intro p h
  obtain ⟨h₁,h₂⟩ := hI p h
  exact pair_bound ha hb hδ hh hR hC hP hA hr hB hO he hv hε ht hp hframe hcost
    hk (by omega) (by omega) (hf _ h₁) (hf _ h₂) (hs _ h₁) (hF _ h₁) (hF _ h₂)

theorem diagonal_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hP : 0 ≤ P) (hA : C*R ≤ A) (hr : δ*h ≤ r)
    (hB : 0 ≤ B) (hO : ∀ z, radius (O z) = radius z) (he : ExteriorEstimate α C)
    (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^L ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hframe : HasFrame S V δ h B) (hcost : |ν| * price α h B A L ≤ J)
    (hi : i < L) (hf : ∀ j ≤ i, SmoothPeriodic (F j)) (hs : ∀ j ≤ i, tsupport (F j) ⊆ S)
    (hF : ∀ j ≤ i, Bound S V A (L-j) (F j) (coefficient P j)) :
    Bound S V A (L-(i+1)) (diagonal α δ r ν O F i)
      (J * ∑ p ∈ antidiagonal i, coefficient P p.1 * coefficient P p.2) := by
  rw [← Nat.sub_sub]
  exact sum_pairs ha hb hδ hh hR hC hP hA hr hB hO he hv hε ht hp hframe hcost
    (by omega) (by omega) hf hs hF (fun p h => by
      have := mem_antidiagonal.mp h
      constructor <;> omega)

theorem discarded_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hP : 0 ≤ P) (hA : C*R ≤ A) (hr : δ*h ≤ r)
    (hB : 0 ≤ B) (hO : ∀ z, radius (O z) = radius z) (he : ExteriorEstimate α C)
    (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^L ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hframe : HasFrame S V δ h B) (hcost : |ν| * price α h B A L ≤ J)
    (hJ : 0 ≤ J) (hsmall : 8*P ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hkL : k+n ≤ L)
    (hf : ∀ j ≤ n, SmoothPeriodic (F j)) (hs : ∀ j ≤ n, tsupport (F j) ⊆ S)
    (hF : ∀ j ≤ n, Bound S V A (L-j) (F j) (coefficient P j)) :
    Bound S V A (k-1) (discarded α δ r ν O F n)
      (4 * J * ((n:ℝ)+1)^2 * (8*P)^n) := by
  refine (sum_pairs ha hb hδ hh hR hC hP hA hr hB hO he hv hε ht hp hframe hcost
    hk hkL hf hs hF (I := tail n) (fun p h =>
      ⟨(mem_tail.mp h).1,(mem_tail.mp h).2.1⟩)).weaken ((mul_nonneg hC.le hR).trans hA) ?_
  exact (mul_le_mul_of_nonneg_left (tail_sum hP hsmall n) hJ).trans_eq (by ring)

end GsqgSingular.BareTangent
