module

public import GsqgSingular.PropagatorSourceReturn

@[expose] public section

/-! # Equivalence of the two comparisons of continuous sources in ev:cont -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter Horizontal Horizontal.VerticalJet
open Capped (Grid)
open scoped Topology

variable {I : Type*} {p : Filter I} {a s : ℝ} {u : I → ℝ}
    {ε α K L P f Q S h D : ℝ} {φ : ℝ → ℝ} {M b c : ℕ}
    {w : StripProfile α ε φ} {G : Grid}
    {F : ℤ → C(Icc s 0,Jet (domain ε) M)}
    {F' : ∀ i, ℤ → C(Icc (u i) 0,Jet (domain ε) M)}

/-- One can test convergence either on the varying source intervals
or after constant extension to a single interval. The latter may start
at −Q². This is for fixed scales, lattice and finite cap. -/
theorem sourceNorm_common_iff (H : DiscardScale L P f Q S h s D)
    (A₀ : DiscardScale L P f Q S h a D) (hs : a ≤ s)
    (hu : ∀ i, u i ∈ Icc a (-S)) (hl : Tendsto u p (𝓝 s)) (hK : 0 ≤ K)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    ((∀ i, (sourcePrices w K L P f Q S h D b c G
      (fun j => align (u i) (F j) - F' i j)).Nonempty) ∧
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align (u i) (F j) - F' i j)) p (𝓝 0)) ↔
    ((∀ i, (sourcePrices w K L P f Q S h D b c G
      (fun j => align a (F j) - align a (F' i j))).Nonempty) ∧
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align a (F j) - align a (F' i j))) p (𝓝 0)) := by
  refine ⟨?_,fun h₁ => sourceNorm_common_tendsto A₀ hu h₁.1 h₁.2⟩
  rintro ⟨h₁,h₂⟩
  have hU (i : I) : DiscardScale L P f Q S h (u i) D :=
    { A₀ with start := ⟨A₀.start.1.trans (hu i).1,(hu i).2⟩ }
  obtain ⟨ha,ha'⟩ := sourceNorm_return H A₀ hs hu hl hK hF
  obtain ⟨hb,hb'⟩ := sourceNorm_align_zero A₀ hU hK h₁ h₂
  have ht := ha'.add hb'
  rw [add_zero] at ht
  have he (i : I) :
      (fun j => align a (F j) - align a (F' i j)) =
        (fun j => align a (F j) - align a (align (u i) (F j))) +
          (fun j => align a (align (u i) (F j) - F' i j)) := by
    funext j
    rw [Pi.add_apply,align_sub,sub_add_sub_cancel]
  have hm (i : I) : (sourcePrices w K L P f Q S h D b c G
      (fun j => align a (F j) - align a (F' i j))).Nonempty := by
    rw [he i]
    exact ⟨_,sourcePrices_add A₀ (ha i) (hb i)⟩
  refine ⟨hm,squeeze_zero (fun i => sourceNorm_nonneg A₀ (hm i)) ?_ ht⟩
  intro i
  rw [he i]
  exact sourceNorm_add A₀ (ha i) (hb i)

theorem DiscardScale.anchor (H : DiscardScale L P f Q S h s D) :
    DiscardScale L P f Q S h (-(Q^2)) D :=
  { H with start := ⟨le_rfl,H.start.1.trans H.start.2⟩ }

end GsqgSingular.Propagator
