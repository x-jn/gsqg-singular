/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileNonempty

@[expose] public section

/-!
# Existence of the first input problem at every carrier degree

The profile and the frequency interval are chosen for each strict
exponent. The last implication requires a nonlinear correction.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget

variable {α : ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

theorem trial_all (ha : 1 < α) (hu : α < 2) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (R e : ℝ) (φ : ℝ → ℝ) (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
      (κ : ℝ) (d : coefficientData) (M : ℝ) (v : WaveBounds),
      0 < κ ∧ 0 ≤ M ∧ v.good ∧ (∀ i, ∀ z ∈ Carrier.pairs p, 0 ≤ d i z) ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ C : ℝ, 1 ≤ C → ∀ᶠ b : ℝ in atTop,
        let L := Scales.L b 0
        ∃ (hL : 2 ≤ L) (f : ℝ) (u : ℝ → ℂ) (Z : Carrier.Coeff)
          (a : Choice α R L κ h p d f u Z),
        Nonempty (a.torus (a.scale s hL).W s) ∧
        ∀ K : ℕ → ℝ, ∃ J : ℕ → ℝ, (∀ j, 0 ≤ J j) ∧
          let I : ℕ → ℝ := fun j => max 1 (J j)
          Nonempty (Choice.Input α b f c C I) ∧
          ∀ (F : a.torus (a.scale s hL).W s) (B : ℝ) (n : ℕ),
          ∃ g : Choice.Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL,
            a.Exterior s hL I B n g ∧
            ∀ z, a.Correction s hL F K g z →
              a.Produced s c C (max 1 (threshold α h)) M v K J I B n := by
  obtain ⟨R,e,he,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,h⟩ := Band.bump_exists he
  have s : Band.Scales (α-1) R e := hs e he le_rfl
  obtain ⟨κ,d,hκ,hd,c₁,C₁,M,h₁,h₂,hM,H⟩ :=
    first_trial (lo := bottom α h) (hi := threshold α h) ha hu s h hp
      (bottom_pos s h) le_rfl le_rfl
  let v : WaveBounds := ⟨c₁,C₁,bottom α h,threshold α h,0⟩
  have hv : v.good := ⟨h₁,h₂,bottom_pos s h,interval s h,le_rfl⟩
  refine ⟨R,e,φ,s,h,κ,d,M,v,hκ,hM,hv,hd,?_⟩
  intro c hc hc' C hC
  filter_upwards [H v hv rfl rfl le_rfl le_rfl c hc C] with b Hb
  obtain ⟨hL,_,_,f,u,Z,a,hF,hK⟩ := Hb
  refine ⟨hL,f,u,Z,a,hF,?_⟩
  intro K
  obtain ⟨J,hJ,hout⟩ := hK K
  let I : ℕ → ℝ := fun j => max 1 (J j)
  exact ⟨J,hJ,trial_nonempty ha a.period.hd a.small hc' hC
    (fun j => le_max_left 1 (J j)) b,fun F => hout F I⟩

end GsqgSingular.FirstProfile
