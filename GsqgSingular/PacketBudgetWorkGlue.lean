/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWork
public import GsqgSingular.Horizontal.LatticeInverse

@[expose] public section

/-!
# Pasting clock estimates without losing a time supremum

Coincidence of the physical observations determines the whole vertical
jet at the joining times, hence every Fourier coefficient by inversion.
Only a factor of two is paid when the two estimates have the same bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Set
open scoped ENNReal
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 660000

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {m : ℕ}
    {ε K : ℝ} {G : Grid} {W : Weights S} {U V : Work G K W ε m} {t : S}

theorem work_coeff_eq (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : ∀ x y, workValue U x t y = workValue V x t y) (n : ℤ) :
    coeff U n t = coeff V n t := by
  have hs (x : ℝ) : synth G (ENNReal.ofReal K) W (domain ε) m x t U =
      synth G (ENNReal.ofReal K) W (domain ε) m x t V := by
    obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
    apply coord_zero_injective _ m hl hd
    exact ContinuousMap.ext (h x)
  rw [inversion U,inversion V]
  simp only [hs]

theorem work_value_eq (h : ∀ n, coeff U n t = coeff V n t) (x : ℝ) (y : domain ε) :
    workValue U x t y = workValue V x t y := by
  unfold workValue
  apply congrArg
  apply (synth_hasSum U x t).unique
  exact (synth_hasSum V x t).congr_fun (fun n => by rw [wave,wave,h n])

theorem closed_paste {A B : Set S} (ha : IsClosed A) (hb : IsClosed B)
    (hab : A ∪ B = univ) (h : ∀ t ∈ A ∩ B, ∀ n, coeff U n t = coeff V n t) :
    ∃ X : Work G K W ε m, ‖X‖ ≤ ‖U‖ + ‖V‖ ∧
      (∀ t ∈ A, ∀ n, coeff X n t = coeff U n t) ∧
      (∀ t ∈ B, ∀ n, coeff X n t = coeff V n t) := by
  classical
  let f := fun (n : ℤ) (t : S) => if t ∈ A then coeff U n t else coeff V n t
  have hae (n : ℤ) (t : S) (ht : t ∈ A) : f n t = coeff U n t := ite_eq_left ht
  have hbe (n : ℤ) (t : S) (ht : t ∈ B) : f n t = coeff V n t := by
    by_cases hA : t ∈ A
    · exact (hae n t hA).trans (h t ⟨hA,ht⟩ n)
    · exact ite_eq_right hA
  have hc (n) : Continuous (f n) := by
    have hx : ContinuousOn (f n) A := (coeff U n).continuous.continuousOn.congr (hae n)
    have hy : ContinuousOn (f n) B := (coeff V n).continuous.continuousOn.congr (hbe n)
    rw [← continuousOn_univ,← hab]
    exact hx.union_of_isClosed hy ha hb
  let F := fun n => (⟨f n,hc n⟩ : C(S,Jet (domain ε) m))
  let J := ENNReal.ofReal K
  have he (n) : weight W J (G.freq n) (F n) ≤
      weight W J (G.freq n) (coeff U n) + weight W J (G.freq n) (coeff V n) := by
    refine Weights.envelope_le _ _ _
      (add_nonneg (weight_nonneg ..) (weight_nonneg ..)) ?_
    intro t
    change _ * Horizontal.A _ _ (f n t) ≤ _
    by_cases ht : t ∈ A
    · rw [hae n t ht]
      exact ((atFreq W J _).le_envelope _ (coeff U n) t).trans
        (le_add_of_nonneg_right (weight_nonneg ..))
    · rw [show f n t = coeff V n t from ite_eq_right ht]
      exact ((atFreq W J _).le_envelope _ (coeff V n) t).trans
        (le_add_of_nonneg_left (weight_nonneg ..))
  have hs := (hasSum_weight U).add (hasSum_weight V)
  have hF : Capped.Finite G J W F :=
    Summable.of_nonneg_of_le (fun _ => weight_nonneg ..) he hs.summable
  refine ⟨hF.toSpace,?_,?_,?_⟩
  · rw [hF.norm]
    exact hasSum_le he (Summable.hasSum hF) hs
  · intro t ht n
    rw [hF.coefficient]
    exact hae n t ht
  · intro t ht n
    rw [hF.coefficient]
    exact hbe n t ht

end GsqgSingular.PacketBudget
