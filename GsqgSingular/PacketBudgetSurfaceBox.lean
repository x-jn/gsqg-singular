/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSurface
public import GsqgSingular.PacketBudgetBoth

@[expose] public section

/-!
# A single compact parameter set for both amplitude regimes

The upper right corner of the rectangle is excluded. Thus the largest
amplitude is never tested against the largest horizontal scale. The
parameter set of the exterior schedules itself need not be compact.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Set
open LateIteration (Tracked clamp uniform)
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 980000

def surfaceBox (δ X Y Γ Ω : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 Γ ×ˢ Icc δ Y) ∩ {z | z.2 ≤ X ∨ z.1 ≤ Ω}

theorem surface_compact (δ X Y Γ Ω : ℝ) : IsCompact (surfaceBox δ X Y Γ Ω) := by
  have h₁ : IsClosed {z : ℝ × ℝ | z.2 ≤ X} := isClosed_le continuous_snd continuous_const
  have h₂ : IsClosed {z : ℝ × ℝ | z.1 ≤ Ω} := isClosed_le continuous_fst continuous_const
  have h : IsCompact (Icc (0:ℝ) Γ ×ˢ Icc δ Y) := isCompact_Icc.prod isCompact_Icc
  exact h.inter_right (h₁.union h₂)

variable {F : Type*} [TopologicalSpace F] {Q : F → Moving}
    {I : Set ℝ} [CompactSpace I]
    {G : Grid} {m : ℕ} {K ρ ε δ R X Y Γ Ω : ℝ}
    {err : ℝ → ℝ → ℝ → ℝ → ℂ} {σ r : F × I → ℝ}

theorem tracked_two_clocks (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hδ : 0 < δ) (hδY : δ ≤ Y) (hY : Y ≤ 1)
    (hX : 0 < X) (hΓ : 0 ≤ Γ) (hΩ : 1 ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hsc : Continuous σ) (hrc : Continuous r)
    (hbox : ∀ z, (σ z,r z) ∈ surfaceBox δ X Y Γ Ω)
    (he : ∀ (T : Type) [Nonempty T] (u v : T → ℝ), (∀ t, 0 ≤ u t) → (∀ t, 0 < v t) →
      ((∀ t, v t ≤ X ∧ u t ≤ Γ) ∨ (∀ t, v t ≤ Y ∧ u t ≤ Ω)) →
      UniformError G m m K ρ ε u v err R)
    (U : ∀ a, (Q a).Paths G K (domain ε) m)
    (hu : ∀ (a : F) (t : I) x y, workValue (U a) x (clamp I (Q a) t) y =
      err (σ (a,t)) (r (a,t)) x y) : Tracked I U := by
  let S := surfaceBox δ X Y Γ Ω
  let : CompactSpace S := isCompact_iff_compactSpace.mp (surface_compact δ X Y Γ Ω)
  let : Nonempty S :=
    ⟨⟨(0,δ),⟨⟨⟨le_rfl,hΓ⟩,⟨le_rfl,hδY⟩⟩,Or.inr (zero_le_one.trans hΩ)⟩⟩⟩
  let s := fun t : S => t.val.1
  let b := fun t : S => t.val.2
  have hs : Continuous s := continuous_fst.comp continuous_subtypeVal
  have hb : Continuous b := continuous_snd.comp continuous_subtypeVal
  obtain ⟨V,_,hv⟩ := two_clocks (W := uniform S) (σ := s) (r := b)
    h₀ hε hX hΩ hK (fun _ => hρ) (fun _ => le_rfl)
    (fun t => t.property.1.1.1) (fun t => hδ.trans_le t.property.1.2.1)
    (fun t => t.property.1.2.2.trans hY) hs hb
    (fun t => t.property.1.1.2) (fun t => t.property.1.2.2)
    (fun t => t.property.2) (he S)
  let f := fun z => (⟨(σ z,r z),hbox z⟩ : S)
  have hf : Continuous f := (hsc.prodMk hrc).subtype_mk hbox
  exact tracked_of_surface V h₀ hε U f hf fun a t x y =>
    (hu a t x y).trans (hv (f (a,t)) x y).symm

end GsqgSingular.PacketBudget
