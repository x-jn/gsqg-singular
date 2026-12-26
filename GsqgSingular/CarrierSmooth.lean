/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTail
public import GsqgSingular.CarrierTrace

@[expose] public section

/-!
# Spatial smoothness of the exact uncut potential and the error
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal.VerticalJet PacketBudget
open scoped ContDiff

variable {α ε R ρ B L Ω c l r : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {f : ℝ → ℂ} {Z : Coeff}

theorem WaveAt.smooth (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ l f Z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ))) :
    ContDiffOn ℝ ∞ (displacement p Z r) (Set.univ ×ˢ domain ε) ∧
    ContDiffOn ℝ ∞ (fun z : Point => truncationError α ε l φ p Z r z.1 z.2)
      (Set.univ ×ˢ domain ε) ∧
    ContDiffOn ℝ ∞ (fun z : Point => potentialChange α l φ p Z r z.1 z.2)
      (Set.univ ×ˢ domain ε) := by
  have hprob := h.probability
  obtain ⟨H,_,_,_,_,_,_,_,_,s,_,_,_,_,_,_,hw⟩ := w
  obtain ⟨hest,hs⟩ := hw r hr
  have hd (V : Coeff) (hV : ∀ j k, Regular ε (V j k)) :
      ContDiffOn ℝ ∞ (displacement p V r) (Set.univ ×ˢ domain ε) := by
    rw [displacement_eq,contDiffOn_infty]
    exact fun _ => trace_smooth hV H.small H.upper contDiff_const _ _ _ _ _
  have he : ContDiffOn ℝ ∞ (fun z : Point => truncationError α ε l φ p Z r z.1 z.2)
      (Set.univ ×ˢ domain ε) := by
    rw [contDiffOn_infty]
    intro m
    exact vertical_tsum H.small H.upper hρ hr.1 hB (s.potential H)
      (m := m) (p := p) (fun a => (hest a m).2.2.1)
  refine ⟨hd Z s.regular,he,?_⟩
  have hb := hd _ (s.bundle_regular H)
  refine ((Complex.reCLM.contDiff.comp_contDiffOn he).add hb).congr ?_
  intro z hz
  change potentialChange α l φ p Z r z.1 z.2 =
    (truncationError α ε l φ p Z r z.1 z.2).re +
    displacement p (bundle α ε l φ p Z) r z
  rw [truncationError,(hs z.1 z.2 hz.2).2.1.tsum_eq,Complex.sub_re,Complex.ofReal_re]
  exact (sub_add_cancel _ _).symm

end GsqgSingular.Carrier
