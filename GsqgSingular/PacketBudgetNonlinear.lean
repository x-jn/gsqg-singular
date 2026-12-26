/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetFinite

@[expose] public section

/-!
# The increment of the graph potential with a live or frozen mask

The two Taylor series are grouped by their common arity. Their
difference is the extracted series of normalized physical errors.
Both primitive increments are proved integrable on the strip.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory Finset
open GraphKernel (Tuple strip Small increment)

variable {I : Type*} [Fintype I] {m : ℕ} {G : Grid} {C : ℤ → ℂ} {u : ℝ}

def jumpTerm (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (x y : ℝ) (n : ℕ) :=
  ∫ z, GraphKernel.term T.α T.c T.χ T.q y (realJump T η j x y) n z ∂strip

def jumpPotential (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (x y : ℝ) :=
  increment T.α T.c T.χ T.q y (realJump T η j x y)

theorem jump_term (T : Tuple I m) (j : I → ℕ) (h : realTable T j)
    {η : ℝ → ℂ} (hη : ∀ s, (η s).im = 0) (x y : ℝ) (n : ℕ)
    (hi : ∀ v : Fin (n+1) → I, Integrable
      (maskedDensity (restrictModes T v) η (j ∘ v) x y) strip) :
    jumpTerm T η j x y n =
      ∑ v : Fin (n+1) → I, ∫ z, maskedDensity (restrictModes T v) η (j ∘ v) x y z ∂strip := by
  simp_rw [jumpTerm,degree_density T j h hη]
  exact integral_finsetSum _ (fun v _ => hi v)

theorem degree_error (T : Tuple I m) (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i))
    (j : I → ℕ) (h : realTable T j) (hη : ∀ s, (expansion G C s).im = 0)
    (x : ℝ) (y : domain T.ε) (n : ℕ)
    (hi : ∀ w : ModeWord I, Integrable
      (maskedDensity (restrictModes T w.2) (expansion G C) (j ∘ w.2) x y) strip) :
    HasSum (fun v => wordError T G C k j u x y ⟨n,v⟩)
      (((u⁻¹:ℝ):ℂ) * (jumpTerm T (expansion G C) j x y n -
        jumpTerm T (fun _ => expansion G C x) j x y n)) := by
  have hf (v : Fin (n+1) → I) :=
    frozen_integral (restrictModes T v) (j ∘ v) (expansion G C x) x y
  rw [jump_term T j h hη x y n (fun v => hi ⟨n,v⟩),
    jump_term T j h (fun _ => hη x) x y n (fun v => (hf v).1),
    ← sum_sub_distrib,mul_sum]
  refine (hasSum_fintype _).congr_fun fun v => ?_
  have he := (hf v).2
  rw [word_pitch T k hk ⟨n,v⟩] at he
  rw [he]
  rfl

theorem potential_series_eq (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (x y : ℝ)
    {D L : ℝ} (hm : Measurable (realJump T η j x y))
    (hs : Small (domain T.ε) y D L (realJump T η j x y)) :
    Integrable (jumpPotential T η j x y) strip ∧
    HasSum (jumpTerm T η j x y) (∫ z, jumpPotential T η j x y z ∂strip) :=
  (GraphKernel.integrated_series T.ha T.hb T.hc T.cutoff T.bound T.profile.continuous
    T.profile.bound T.profile.support hm hs).2.2

theorem extraction_increment (T : Tuple I m) (k : I → ℤ)
    (hk : ∀ i, T.k i = G.freq (k i))
    (j : I → ℕ) (h : realTable T j) (hη : ∀ s, (expansion G C s).im = 0)
    (x : ℝ) (y : domain T.ε) {Z : ℂ}
    (hi : ∀ w : ModeWord I, Integrable
      (maskedDensity (restrictModes T w.2) (expansion G C) (j ∘ w.2) x y) strip)
    (hz : HasSum (wordError T G C k j u x y) Z)
    {D L D₀ L₀ : ℝ}
    (hm : Measurable (realJump T (expansion G C) j x y))
    (hs : Small (domain T.ε) y D L (realJump T (expansion G C) j x y))
    (hm₀ : Measurable (realJump T (fun _ => expansion G C x) j x y))
    (hs₀ : Small (domain T.ε) y D₀ L₀ (realJump T (fun _ => expansion G C x) j x y)) :
    let live := jumpPotential T (expansion G C) j x y
    let frozen := jumpPotential T (fun _ => expansion G C x) j x y
    Integrable live strip ∧ Integrable frozen strip ∧
    Z = ((u⁻¹:ℝ):ℂ) * ((∫ z, live z ∂strip) - ∫ z, frozen z ∂strip) := by
  intro live frozen
  obtain ⟨h₁,h₂⟩ := potential_series_eq T _ j x y hm hs
  obtain ⟨h₃,h₄⟩ := potential_series_eq T _ j x y hm₀ hs₀
  have hr := hz.sigma (fun n => degree_error T k hk j h hη x y n hi)
  exact ⟨h₁,h₃,hr.unique ((h₂.sub h₄).mul_left _)⟩

end GsqgSingular.PacketBudget
