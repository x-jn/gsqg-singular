/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionScale
public import GsqgSingular.CarrierStripMasses
public import GsqgSingular.LateStartExtracted

@[expose] public section

/-!
# Smallness of both actual packet fields

The shell mass estimates apply to the same finite solution of the
homological equations, and separately on the two time windows. The
constants are independent of the grid, the cap and the motion.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph (Motion Moving CutBound eta)
open LateStart (localized pureWave shellMass shellMass_nonneg waves_small)
open Carrier.Lift.Allowance (shellPath)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

variable {α ε Ω δ c B : ℝ} {φ : ℝ → ℝ} {p : ℕ} {D : coefficientData}

theorem motion_small (α : ℝ) (hφ : Band.Bump ε φ)
    (hc : 0 < c) (hδ : 0 < δ) (hΩ : 0 ≤ Ω) (hB : 0 ≤ B)
    (E : ℝ) (m : ℕ) (hp : 1 ≤ p)
    (hD : ∀ a, ∀ z ∈ Carrier.pairs p, 0 ≤ D a z) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E,
      c ≤ A.c₀ → δ ≤ A.f → A.f ≤ Ω →
      ∀ (f : ℝ → ℂ) (Z : Carrier.Coeff)
        (s : Carrier.Solution α ε A.f (nextScale l ^ (-40:ℝ)) φ f p Z),
      Carrier.Region α ε A.f φ → Carrier.Resolves α ε A.f (nextScale l ^ (-40:ℝ)) φ →
      Carrier.Controlled p ε (nextScale l ^ (-40:ℝ)) Z D →
      ∀ (b j : ℕ) (G : Grid) (K Δ v : ℝ) (hK : 0 ≤ K),
      let P := A.clock α b j
      let S := A.stretch α b j
      let X := shellPath P G K m s.regular
      CutBound G Δ 0 m K P.base B v →
      ‖S.toPlain (localized (P.admissible hK) Δ p X)‖ ≤ 1/32 ∧
      ∀ x, ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) X)‖ ≤ 1/32 := by
  let M := max 1 (B * Real.log 2)
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ := zero_le_one.trans hM
  obtain ⟨N,_,hMass⟩ := Carrier.Lift.Allowance.masses α Ω hφ m hp hD hM₀
  filter_upwards [motion_plain_room (N := N) hc hδ hΩ (by norm_num : (0:ℝ)<1/32) E m]
    with l hroom A hA hA₁ hA₂ f Z s hR hres hZ b j G K Δ v hK P S X hb
  have hr : P.r₀ ≤ P.L ^ (-78:ℝ) := (motion_start A α b j).le
  have hMass' := hMass P hA₂ hr s hR hres hZ G K
  obtain ⟨hJ,hb'⟩ := hroom A hA hA₁ hA₂ α b j
  exact waves_small S hK X hb hB (le_max_right _ _) hM
    (le_add_of_nonneg_left hΩ) hJ
    (hb' _ _ (shellMass_nonneg X hM₀ P.I p) hMass'.1 hMass'.2.1)

end GsqgSingular.PacketBudget
