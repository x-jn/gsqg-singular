/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWorkGlue

@[expose] public section

/-!
# One path for both amplitude regimes

Clamp only the amplitude in the first path and only the horizontal
scale in the second. On the overlap both paths compute exactly the
same physical error. This avoids requiring a single worst-case bound
on the product of the large early horizontal scale with the large
late amplitude.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Set
open scoped ENNReal
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  {m : ℕ} {ε K ρ R X Y Γ Ω : ℝ} {err : ℝ → ℝ → ℝ → ℝ → ℂ}
  {G : Grid} {σ r : S → ℝ} {W : Weights S}

set_option maxHeartbeats 670000 in
theorem two_clocks [FirstCountableTopology S] (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hX : 0 < X) (hΩ : 1 ≤ Ω)
    (hK : 0 ≤ K) (hρ : ∀ t, W.ρ t ≤ ρ) (hω : ∀ t, W.ω t ≤ 1)
    (hσ : ∀ t, 0 ≤ σ t) (hr : ∀ t, 0 < r t) (hw : ∀ t, r t ≤ W.w t)
    (hsc : Continuous σ) (hrc : Continuous r)
    (hΓ : ∀ t, σ t ≤ Γ) (hY : ∀ t, r t ≤ Y) (hc : ∀ t, r t ≤ X ∨ σ t ≤ Ω)
    (he : ∀ u v : S → ℝ, (∀ t, 0 ≤ u t) → (∀ t, 0 < v t) →
      ((∀ t, v t ≤ X ∧ u t ≤ Γ) ∨ (∀ t, v t ≤ Y ∧ u t ≤ Ω)) →
      UniformError G m m K ρ ε u v err R) :
    InWork G m K W ε σ r err (2*R) := by
  let a := fun t => min (r t) X
  let b := fun t => min (σ t) Ω
  have ha (t) : 0 < a t := lt_min (hr t) hX
  have hb (t) : 0 ≤ b t := le_min (hσ t) (zero_le_one.trans hΩ)
  obtain ⟨U,hU,hu⟩ := (he σ a hσ ha (.inl fun t => ⟨min_le_right _ _,hΓ t⟩)).inWork
    hK hρ hω hσ ha (fun t => (min_le_left _ _).trans (hw t)) hsc (hrc.min continuous_const)
  obtain ⟨V,hV,hv⟩ := (he b r hb hr (.inr fun t => ⟨hY t,min_le_right _ _⟩)).inWork
    hK hρ hω hb hr hw (hsc.min continuous_const) hrc
  let A := {t | r t ≤ X}
  let B := {t | σ t ≤ Ω}
  have hA : IsClosed A := isClosed_le hrc continuous_const
  have hB : IsClosed B := isClosed_le hsc continuous_const
  have hAB : A ∪ B = univ := eq_univ_of_forall hc
  have hu' (t) (ht : t ∈ A) (x : ℝ) (y : domain ε) :
      workValue U x t y = err (σ t) (r t) x y := by
    rw [hu,show a t = r t from min_eq_left ht]
  have hv' (t) (ht : t ∈ B) (x : ℝ) (y : domain ε) :
      workValue V x t y = err (σ t) (r t) x y := by
    rw [hv,show b t = σ t from min_eq_left ht]
  have hh (t) (ht : t ∈ A ∩ B) := work_coeff_eq (U := U) (V := V) (t := t) h₀ hε
    (fun x y => (hu' t ht.1 x y).trans (hv' t ht.2 x y).symm)
  obtain ⟨P,hP,h₁,h₂⟩ := closed_paste hA hB hAB hh
  refine ⟨P,hP.trans ((add_le_add hU hV).trans_eq (two_mul _).symm),?_⟩
  intro t x y
  rcases hc t with h|h
  · exact (work_value_eq (h₁ t h) x y).trans (hu' t h x y)
  · exact (work_value_eq (h₂ t h) x y).trans (hv' t h x y)

end GsqgSingular.PacketBudget
