/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileFinal
public import GsqgSingular.FirstProfileNonempty
public import GsqgSingular.FirstProfileObservable

@[expose] public section

/-!
# Nonempty spectral first-strip trials for every strict exponent

The floor and upper bounds work for every truncation and observation
threshold. This is the first transported layer with the younger-cell
velocity, before finding a consistent orbit of all layers.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter Scales FrameChain
open scoped Real

variable {α : ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

theorem first_witness (ha : 1 < α) (hu : α < 2) :
    ∃ (R e : ℝ) (φ : ℝ → ℝ) (_s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
      (κ D M : ℝ) (v : WaveBounds),
    0 < κ ∧ 0 ≤ D ∧ 0 ≤ M ∧ v.good ∧
    ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ C : ℝ, 1 ≤ C → ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (J : ℕ → ℝ), f ∈ Icc (bottom α h) (threshold α h) ∧
      (∀ j, 0 ≤ J j) ∧ TrialChoice.Seeds ha hu v b c C e D κ M f φ J ∧
      let I : ℕ → ℝ := fun j => max 1 (J j)
      let δ := width α (L b 0) f
      0 < δ ∧ δ ≤ 1 ∧
      ∀ (B : ℝ) (n : ℕ), ∃ (x : Choice.Input α b f c C I) (g : Path),
        State α b δ f (1/16) M v J (TrialYoung.initialData ha hu.le B n (1/16) x) g ∧
        TrialChoice.spectral ha hu B e D κ φ n x f g ∧
        ∀ t ∈ Icc 0 (T b), g t 0 = 1 ∧ g t (0,π) = 0 ∧
          mean (fun y => g t y ^ 2) = mean (fun y => g 0 y ^ 2) := by
  obtain ⟨R,e,he,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,h⟩ := Band.bump_exists he
  have s : Band.Scales (α-1) R e := hs e he le_rfl
  obtain ⟨κ,D,c₁,C₁,M,hκ,hD,hl,hh,hM,H⟩ :=
    first_seeds (lo := bottom α h) (hi := threshold α h) ha hu s h
      (bottom_pos s h) le_rfl le_rfl
  let v : WaveBounds := ⟨c₁,C₁,bottom α h,threshold α h,0⟩
  have hv : v.good := ⟨hl,hh,bottom_pos s h,interval s h,le_rfl⟩
  refine ⟨R,e,φ,s,h,κ,D,M,v,hκ,hD,hM,hv,?_⟩
  intro c hc hc' C hC
  filter_upwards [H v hv rfl rfl le_rfl le_rfl c hc C] with b hb
  obtain ⟨f,J,hf,hδ,hd,hJ,HJ⟩ := hb
  refine ⟨f,J,hf,hJ,HJ,hδ,hd,?_⟩
  intro B n
  obtain ⟨x,g,Q,hg⟩ := seed_witness (I := fun j => max 1 (J j)) HJ hδ hd hc' hC
    (fun j => le_max_left 1 (J j)) B n
  refine ⟨x,g,Q,hg,fun t ht => ⟨Q.plateau t ht 0 ?_,Q.outside t ht (0,π) ?_ ?_,?_⟩⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change _ ≤ |π|
    rw [abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  · exact (abs_of_pos Real.pi_pos).le
  · exact Q.l2_eq ha hu hδ hd (OnCell.trial ha hu.le B n hδ x) ht

end GsqgSingular.FirstProfile
