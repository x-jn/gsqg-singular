/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripMasses
public import GsqgSingular.CarrierStripStrong
public import GsqgSingular.CarrierStripRates
public import GsqgSingular.CarrierStripModeSource

@[expose] public section

/-!
# All finite homogeneous estimates on one moving grid

The displacement, primitive and predicted velocity use the same
coefficient table, even in the zero mode. The constants precede
the moving data.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000

namespace Allowance
variable {α ε Ω B C : ℝ} {m p : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {D : coefficientData}

def FiniteShells (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ) (B : ℝ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) (H : Region α ε P.f φ)
    (C C₂ C₃ : ℝ) : Prop :=
  let z := shellPath P G K m s.regular
  let v := shellPath P G K m (s.prim_regular H)
  let b := shellPath P G K m (s.bundle_regular H)
  Masses P G K m B s H C ∧
    ∀ j ∈ Finset.Icc 2 p,
      Strong P G K m (z j) C₂ (P.L^2) ∧ Strong P G K m (v j) C₃ (P.L^40) ∧
      Signs (-1) (z j) ∧ Signs 1 (v j) ∧ Signs 1 (b j) ∧
      b j = shellPath P G K m (s.line_regular H) j + shellPath P G K m (s.potential H) j ∧
      ∀ i : ℤ, LateGraph.symbol (G.freq i) • Capped.coeff (v j) i = Capped.coeff (z j) i ∧
        P.TimeDeriv (Capped.coeff (v j) i) (Capped.coeff ((P.f:ℂ) • b j) i)

theorem finite_shells (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hB : 0 ≤ B) :
    ∃ C C₂ C₃ : ℝ, 0 ≤ C ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ (P : LateGraph.Moving), P.f ≤ Ω → P.r₀ ≤ P.L^(-78:ℝ) → P.h = P.f * P.L^(-40:ℝ) →
      ∀ {f : ℝ → ℂ} {Z : Coeff} (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
        (H : Region α ε P.f φ),
      Resolves α ε P.f (P.L^(-40:ℝ)) φ →
      Band.SmoothWave ε φ (α-1) P.f (P.L^(-40:ℝ)) f →
      Entries p ε (P.L^(-40:ℝ)) Z D →
      ∀ (G : Capped.Grid) (K : ℝ), FiniteShells P G K m B s H C C₂ C₃ := by
  obtain ⟨C,hC,hMass⟩ := masses α Ω b m hp hd hB
  let W := max 1 Ω
  have h₁ : 1 ≤ W := le_max_left _ _
  have h₀ := zero_le_one.trans h₁
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet b (m+m+1)
  refine ⟨C,tailCost W W p D (m+m),primitiveCharge p α W Q W D (m+m),hC,
    tailCost_nonneg h₀ _ _ _ _,primitiveCharge_nonneg _ _ _ _ _ _ h₀,?_⟩
  intro P hΩ hr hh f Z s H res hf hc G K
  have hw : P.f ≤ W := hΩ.trans (le_max_right _ _)
  have hμ := (scale_budget P.large).1
  refine ⟨hMass P hΩ hr s H res hc G K,?_⟩
  intro j hj
  obtain ⟨h₂,hp'⟩ := Finset.mem_Icc.mp hj
  have hx : 1 ≤ j := by omega
  exact ⟨strong_wave P G K m s H res hw h₁ hd hc hr hj,
    strong_primitive P G K m s H res hw h₁ hd hc hr hj hq,
    shellPath_signs P G K m s.regular j (displacement_signs s H res hf),
    shellPath_signs P G K m (s.prim_regular H) j (prim_signs s H res hf),
    shellPath_signs P G K m (s.bundle_regular H) j (bundle_signs s H res hf),
    shell_bundle P G K m s H j,fun i => ⟨shell_dx P G K m s H P.fpos hμ
      (Finset.mem_Icc.mpr ⟨hx,hp'⟩) i,shell_velocity P G K m s H P.fpos hμ hh hx i⟩⟩

end Allowance
end GsqgSingular.Carrier.Lift
