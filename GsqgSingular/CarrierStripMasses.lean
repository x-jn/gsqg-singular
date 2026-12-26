/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripMass

@[expose] public section

/-!
# Uniform costs for the localized displacement and primitive

The constant is independent of the moving wave, lattice, cap and time.
Each displacement sum starts explicitly at degree one or two. The
marked primitive allows a derivative to fall on a cutoff factor.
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
set_option maxHeartbeats 1800000

namespace Allowance
variable {α ε B C Ω : ℝ} {p j : ℕ} {Z : Coeff} {φ : ℝ → ℝ}
    {f : ℝ → ℂ} {D : coefficientData}

def Masses (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ) (B : ℝ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) (H : Region α ε P.f φ)
    (C : ℝ) : Prop :=
  let z := shellPath P G K m s.regular
  let v := shellPath P G K m (s.prim_regular H)
  (∑ j ∈ Finset.Icc 1 p, B^j * P.sliceMass P.I (z j)) ≤ C ∧
  (∑ j ∈ Finset.Icc 1 p, B^j * P.sliceMass P.J (z j)) ≤ C ∧
  (∑ j ∈ Finset.Icc 2 p, B^j * P.sliceMass P.I (z j)) ≤ C * P.re * P.L^2 ∧
  (∑ j ∈ Finset.Icc 2 p, B^j * P.sliceMass P.J (z j)) ≤ C * P.r₀ * P.L^2 ∧
  (∑ j ∈ Finset.Icc 2 p, (j:ℝ)*B^(j-1)*‖v j‖) ≤ C * P.r₀ * P.L^40

theorem masses (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : LateGraph.Moving), P.f ≤ Ω → P.r₀ ≤ P.L^(-78:ℝ) →
      ∀ {f : ℝ → ℂ} {Z : Coeff} (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
        (H : Region α ε P.f φ),
      Resolves α ε P.f (P.L^(-40:ℝ)) φ →
      Entries p ε (P.L^(-40:ℝ)) Z D →
      ∀ (G : Capped.Grid) (K : ℝ), Masses P G K m B s H C := by
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet b (m+1)
  let W := max 1 Ω
  let A := leadCost W W m D
  let F := tailCost W W p D m
  let V := primitiveCharge p α W Q W D m
  let C := max (max 0 (B * A + powers B p * F)) (max (powers B p * F) (markedPowers B p * V))
  have hA : B * A + powers B p * F ≤ C :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hF : powers B p * F ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hV : markedPowers B p * V ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro P hΩ hr f Z s H res hc G K
  have h₁ : 1 ≤ W := le_max_left _ _
  have hw : P.f ≤ W := hΩ.trans (le_max_right _ _)
  have hn : 0 ≤ F := tailCost_nonneg (zero_le_one.trans h₁) _ _ _ _
  have hr₀ : P.L^2 * P.r₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans (scale_budget P.large).2.2.2.2.2
  have hre : P.re ≤ P.r₀ :=
    (P.r_mono (neg_nonpos.mpr P.Spos.le)).trans_eq (by simp [LateGraph.Moving.r,Propagator.amplitude])
  let z := shellPath P G K m s.regular
  let v := shellPath P G K m (s.prim_regular H)
  have hz₁ : ‖z 1‖ ≤ A := shell_first P G K m s H res hw h₁ hp hc
  have hz (j) (hj : j ∈ Finset.Icc 2 p) :
      ‖z j‖ ≤ P.r₀ * (F * P.L^2) ∧ P.sliceMass P.I (z j) ≤ P.re * (F * P.L^2) :=
    shell_prices P G K m s.regular (degree_wave (integers G) m s H res hw P.large hd hc
      (V := square P) (fun _ => h₁) (radius_le P hw) (amp_weight P) (amp_limit P hr) hj)
  have hv (j) (hj : j ∈ Finset.Icc 2 p) : ‖v j‖ ≤ P.r₀ * (V * P.L^40) :=
    (shell_prices P G K m (s.prim_regular H) (degree_primitive (integers G) m s H res hw
      P.large hd hc (V := square P) (fun _ => h₁) (radius_le P hw) (amp_weight P)
      (amp_limit P hr) hj P.fpos hq)).1
  obtain ⟨hi,hi'⟩ := price_both (x := fun j => P.sliceMass P.I (z j)) hp hB hn
    ((mul_le_mul_of_nonneg_left hre (sq_nonneg _)).trans hr₀)
    ((P.sliceMass_le P.I _).trans hz₁) (fun j hj => (hz j hj).2)
  obtain ⟨hj,hj'⟩ := price_both (x := fun j => P.sliceMass P.J (z j)) hp hB hn hr₀
    ((P.sliceMass_le P.J _).trans hz₁) (fun j hj => (P.sliceMass_le P.J _).trans (hz j hj).1)
  refine ⟨hi.trans hA,hj.trans hA,hi'.trans ?_,hj'.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF P.re_pos.le) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF P.rpos.le) (sq_nonneg _)
  · have hL := P.Lpos
    refine (price_sum (a := fun j => (j:ℝ)*B^(j-1)) (x := fun j => ‖v j‖)
      (fun j => by positivity) hv).trans ?_
    change markedPowers B p * _ ≤ _
    rw [mul_left_comm P.r₀ V,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV P.rpos.le) (by positivity)

end Allowance
end GsqgSingular.Carrier.Lift
