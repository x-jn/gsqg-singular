/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepTraceCLM

@[expose] public section

/-!
# At most one complex degree of freedom in each initial mode

The reference direction may vanish. No inverse norm is estimated in
this fixed-scale argument. The representatives of every order are
taken in the same line by injectivity into the energy space.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open scoped ComplexConjugate

variable {α ε R s δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (m : ℕ)

theorem SelectedAt.lift_high (k : ℝ) (N : Course ε M s)
    (hk : 7/2 < |k|) : h.lift m k N = 0 := by
  apply w.embed_injective m
  rw [h.embed_lift,h.high _ _ hk,map_zero,map_zero]

theorem SelectedAt.lift_bar (k : ℝ) (N : Course ε M s) :
    h.lift m (-k) (barPath N) = barJet (h.lift m k N) := by
  apply w.embed_injective m
  rw [h.embed_lift,h.2.2.1,extend_bar,Function.comp_apply,barMap_apply]
  exact (embed_bar_eq (h.embed_lift m k N)).symm

theorem SelectedAt.lift_line_pos {k : ℝ} (hk : 0 < k) :
    ∃ v : Jet (domain ε) m, ∀ N, ∃ z : ℂ, h.lift m k N = z • v := by
  by_cases h₀ : ∀ N, h.lift m k N = 0
  · exact ⟨0,fun N => ⟨0,(h₀ N).trans (zero_smul ℂ _).symm⟩⟩
  obtain ⟨A,hA⟩ := not_forall.mp h₀
  have hb : k ≤ 7/2 := le_of_not_gt fun h' =>
    hA (h.lift_high m k A (by rwa [abs_of_pos hk]))
  obtain ⟨v,_⟩ := (h.2.1 k hk A).2 hb
  let W := graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile s)
  have hv₀ (N : Course ε M s) : ∃ z : ℂ, w.embed m (h.lift m k N) = z • W := by
    obtain ⟨_,hN⟩ := (h.2.1 k hk N).2 hb
    rw [h.embed_lift]
    exact (low_line w σ v hN (h.1 k N) (G := extend N) (fun _ _ => rfl)).line
  obtain ⟨c,hc⟩ := hv₀ A
  have hne : c ≠ 0 := by
    intro he
    apply hA
    apply w.embed_injective m
    rw [hc,he,zero_smul,map_zero]
  refine ⟨h.lift m k A, fun N => ?_⟩
  obtain ⟨z,hz⟩ := hv₀ N
  refine ⟨z/c,?_⟩
  apply w.embed_injective m
  rw [_root_.map_smul,hz,hc,smul_smul,div_mul_cancel₀ _ hne]

theorem SelectedAt.lift_line (k : ℝ) :
    ∃ v : Jet (domain ε) m, ∀ N, ∃ z : ℂ, h.lift m k N = z • v := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · obtain ⟨v,hv⟩ := h.lift_line_pos m (neg_pos.mpr hk)
    refine ⟨barJet v,fun N => ?_⟩
    obtain ⟨z,hz⟩ := hv (barPath N)
    refine ⟨conj z,?_⟩
    have he := h.lift_bar m (-k) (barPath N)
    rw [neg_neg,barPath_barPath,hz,barJet_smul] at he
    exact he
  · subst k
    refine ⟨0,fun N => ⟨0,?_⟩⟩
    apply w.embed_injective m
    rw [h.embed_lift,h.2.2.2,extend_zero,Pi.zero_apply,map_zero,zero_smul,map_zero]
  · exact h.lift_line_pos m hk

end GsqgSingular.WeightedStep

