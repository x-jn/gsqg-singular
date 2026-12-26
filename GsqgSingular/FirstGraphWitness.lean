/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphClassical
public import GsqgSingular.FirstGraphInitialRate
public import GsqgSingular.FirstProfileNonempty

@[expose] public section

/-!
# The first periodic graph theorem for every strict exponent

The threshold works for all initial derivative orders and all
finite observed rows. The bound for the fifth derivative of the
oscillation is measured in the true rescaled spatial norm.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open FirstProfile FirstScale Filter
open PacketBudget (degree ballPower)
open Carrier.Lift (startCost)
open scoped Topology

variable {α : ℝ}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem graphs (ha : 1 < α) (hu : α < 2) :
    ∃ (ε : ℝ) (φ : ℝ → ℝ) (lo hi κ A : ℝ),
      0 < ε ∧ ε ≤ 1/10 ∧ Band.Bump ε φ ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < κ ∧ 1 ≤ A ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ C : ℝ, 1 ≤ C →
      ∃ J : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
        let L := Scales.L b 0
        ∃ (f : ℝ) (u : ℝ → ℂ) (H : ℕ → ℝ),
          f ∈ Icc lo hi ∧ 0 < width α L f ∧ width α L f ≤ 1 ∧
          Band.SmoothWave ε φ (α-1) f (L^(-40:ℝ)) u ∧
          (∀ y ∈ Band.I ε, κ ≤ (u y).re) ∧
          (∀ m, H m ∈ Icc 0 (J m * FirstStretch.freq L)) ∧
          ∀ I : ℕ → ℝ, (∀ i, 1 ≤ I i) →
            Nonempty (Choice.Input α b f c C I) ∧
            ∀ (B : ℝ) (n : ℕ), ∃ Y, ClassicalFamily ha hu ε b f A c C φ u H I B n Y := by
  obtain ⟨R,ε,hε,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,h⟩ := Band.bump_exists hε
  have σ := hs ε hε le_rfl
  let q := degree (ballPower α 5)
  let U := max 1 (threshold α h)
  obtain ⟨κ,d,hκ,H⟩ := first_strip ha hu σ h (le_refl q)
  let A := priceAt (plane ha hu σ h) (sizePrice U d)
  have hA : 1 ≤ A := (sizePrice_ge U d).trans
    (priceAt_ge _ (zero_le_one.trans (sizePrice_ge U d)))
  refine ⟨ε,φ,bottom α h,threshold α h,κ,A,hε,σ.thin,h,bottom_pos σ h,
    interval σ h,hκ,hA,?_⟩
  intro c hc hc' C hC
  obtain ⟨K,hK⟩ := H c hc C
  refine ⟨FirstProfile.tracePrice U (startCost U q d) K,?_⟩
  filter_upwards [hK] with b hb
  intro L
  obtain ⟨hL,f,u,Z,a,hf⟩ := hb
  have h₀ := a.pos σ
  refine ⟨f,u,selectedTrace α f U L 5 q d K,a.band,a.period.hd,a.small,a.mode,a.floor,?_,?_⟩
  · exact fun m => ⟨selectedTrace_nn α h₀ U L 5 q d K m,
      initial_rate α d q m K (one_le_two.trans hL) h₀ (a.band.2.trans (le_max_right _ _))⟩
  intro I hI
  exact ⟨trial_nonempty ha a.period.hd a.small hc' hC hI b,fun B n => (hf I B n).family⟩

end GsqgSingular.FirstGraph
