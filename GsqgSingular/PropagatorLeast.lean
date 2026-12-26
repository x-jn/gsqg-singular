module

public import GsqgSingular.PropagatorDiscard
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-! # The least controls of the unprojected potential

The essential supremum convention requires a common full-measure
set only for a countable approximating sequence at each label.
The argument also covers weights that vanish on part of a window.
-/

noncomputable section
namespace GsqgSingular.Propagator

open MeasureTheory Set Filter Horizontal.VerticalJet
open WeightedStep (price rate_nonneg)
open scoped Topology

theorem least_control {μ : Measure ℝ} {F W : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ᵐ t ∂μ, F t ≤ W t * x) :
    ∃ y : ℝ, 0 ≤ y ∧ (∀ᵐ t ∂μ, F t ≤ W t * y) ∧
      ∀ z : ℝ, 0 ≤ z → (∀ᵐ t ∂μ, F t ≤ W t * z) → y ≤ z := by
  let T : Set ℝ := {z | 0 ≤ z ∧ ∀ᵐ t ∂μ, F t ≤ W t * z}
  have ht : T.Nonempty := ⟨x,hx,h⟩
  have hb : BddBelow T := ⟨0,fun _ hz => hz.1⟩
  refine ⟨sInf T,le_csInf ht (fun _ hz => hz.1),?_,fun _ hz h₁ => csInf_le hb ⟨hz,h₁⟩⟩
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_tendsto_sInf ht hb
  have he : ∀ᵐ t ∂μ, ∀ n, F t ≤ W t * u n :=
    ae_all_iff.mpr fun n => (hu' n).2
  filter_upwards [he] with t ht'
  exact ge_of_tendsto (hu.const_mul (W t)) (.of_forall ht')

variable {ε α L K P Q S f h g i k s D : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {J : ℕ → ℝ} {w : StripProfile α ε φ}
    {N : C(Icc s 0,Jet (domain ε) M)}

set_option maxHeartbeats 650000 in
theorem CappedSource.least (hN : CappedSource w K L P f Q S h b c k g i J N) :
    ∃ (g' i' : ℝ) (J' : ℕ → ℝ), CappedSource w K L P f Q S h b c k g' i' J' N ∧
      ∀ (g₁ i₁ : ℝ) (J₁ : ℕ → ℝ), CappedSource w K L P f Q S h b c k g₁ i₁ J₁ N →
        g' ≤ g₁ ∧ i' ≤ i₁ ∧ ∀ j ≤ M, J' j ≤ J₁ j := by
  obtain ⟨⟨hg,hi,hj⟩,hI,hG,hJ⟩ := hN
  obtain ⟨g',hg',hG',h₁⟩ := least_control hg hG
  obtain ⟨i',hi',hI',h₂⟩ := least_control hi hI
  choose J₀ h₀ hJ₀ h₃ using fun j : Fin (M+1) =>
    least_control (hj j (Nat.le_of_lt_succ j.isLt)) (hJ j (Nat.le_of_lt_succ j.isLt))
  let J' (j : ℕ) := if hj : j < M+1 then J₀ ⟨j,hj⟩ else 0
  have he (j : ℕ) (hj : j ≤ M) : J' j = J₀ ⟨j,Nat.lt_succ_of_le hj⟩ :=
    dite_eq_left (Nat.lt_succ_of_le hj)
  refine ⟨g',i',J',⟨⟨hg',hi',?_⟩,hI',hG',?_⟩,?_⟩
  · intro j hj'
    rw [he j hj']
    exact h₀ ⟨j,Nat.lt_succ_of_le hj'⟩
  · intro j hj'
    rw [he j hj']
    exact hJ₀ ⟨j,Nat.lt_succ_of_le hj'⟩
  · rintro g₁ i₁ J₁ ⟨⟨hg₁,hi₁,hj₁⟩,hI₁,hG₁,hJ₁⟩
    refine ⟨h₁ _ hg₁ hG₁,h₂ _ hi₁ hI₁,?_⟩
    intro j hj'
    rw [he j hj']
    exact h₃ ⟨j,Nat.lt_succ_of_le hj'⟩ _ (hj₁ j hj') (hJ₁ j hj')

theorem price_mono {g' i' : ℝ} {J' : ℕ → ℝ}
    (hL : 0 < L) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hle : g' ≤ g ∧ i' ≤ i ∧ ∀ j ≤ M, J' j ≤ J j) (k : ℝ) :
    price M L P D k g' i' J' ≤ price M L P D k g i J := by
  unfold price
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hle.1 (rate_nonneg hL k))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (mul_le_mul_of_nonneg_left hle.2.1 hD)
  exact Finset.sum_le_sum fun j hj => hle.2.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

end GsqgSingular.Propagator
