/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripFirst

@[expose] public section

/-!
# The nonempty family of first-interval carrier equations

The coefficients, frequency, interval and true graph response are
constructed at every exponent in the open interval. This result is an
approximate graph evolution, before the correction equation.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

variable {α ε R L ω c : ℝ} {M p N : ℕ} {Z : Coeff} {φ : ℝ → ℝ}
    {f : ℝ → ℂ} {D : coefficientData} {CQ : ℕ → ℕ → ℝ}

def unit (S : ℝ) (hω : 0 < ω) : Weights (Time.J S) where
  ω := ContinuousMap.const _ ω
  ρ := ContinuousMap.const _ (ω/16)
  w := 1
  ω_pos _ := hω
  ρ_nonneg _ := div_nonneg hω.le (by norm_num)
  w_pos _ := zero_lt_one

theorem duration (hL : 1 ≤ L) : 0 < L^40 := pow_pos (zero_lt_one.trans_le hL) _

def Canonical (R : ℝ) (M : ℕ) (D : coefficientData) (CQ : ℕ → ℕ → ℝ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (hL : 1 ≤ L) (hω : 0 < ω) : Prop :=
  let S := L^40
  let h := (duration hL).le
  let V := unit S hω
  let m := M+1
  let r := exponential S (ω*L^(-40:ℝ)) (L^(-78:ℝ))
  r ⟨S,right_mem_Icc.mpr h⟩ = L^(-78:ℝ) ∧ (∀ t, 0 < r t) ∧
    ∀ (N : ℕ) (hN : 0 < N),
      let w := wave V (first N hN) m s.regular r p
      Spatial V hN h s.regular r f R L p D ∧ Dynamics V hN h m s H r R (CQ m m) ∧
      ∃ (P : KernelData ε m) (A : P.Response V (Mixed.first N hN))
        (e : Strip V (Mixed.first N hN) ε m),
        P.α = α ∧ P.c = GraphKernel.greenConstant α ∧ P.χ = (fun _ => 1) ∧
        P.q = (fun y => (GraphLevel.signedDensity φ y : ℂ)) ∧
        HasSum (omitted V (first N hN) m s H r) e ∧
        KernelData.Hermitian e ∧ Reflected 1 e ∧
        ‖e‖ ≤ errorCost R m (CQ m m) * (L^(-78:ℝ))^2 * (1/L^38)^(p-1) ∧
        Time.Follows h w (Time.scaledX (le_refl (M+1)) (A.apply w - e))


theorem AtScale.canonical {s : Solution α ε ω (L^(-40:ℝ)) φ f p Z}
    {H : Region α ε ω φ} (d : AtScale R (M+1) D CQ s H)
    (hL : 1 ≤ L) (hω : 0 < ω) : Canonical R M D CQ s H hL hω := by
  let V := unit (L^40) hω
  have he (N : ℕ) (hN : 0 < N) := d.exponential hL (duration hL).le hN V
    (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl)
  obtain ⟨hr,hr',_⟩ := he 1 Nat.one_pos
  refine ⟨hr,hr',?_⟩
  intro N hN w
  obtain ⟨_,_,hsp,hdy⟩ := he N hN
  exact ⟨hsp,hdy,hdy.witness (Nat.succ_pos M) (le_refl (M+1)) s H (fun _ => rfl)⟩

theorem first_all (ha : 1 < α) (hb : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (b : Band.Bump ε φ), Band.Scales (α-1) R ε ∧
      ∀ M : ℕ,
        let p := PacketBudget.degree (ballPower α (M+1))
        ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < Ω ∧ 0 < c ∧ (∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) ∧
        ∀ᶠ L : ℝ in atTop,
          ∃ (hL : 1 ≤ L) (ω : ℝ) (hω : 0 < ω) (f : ℝ → ℂ) (Z : Coeff)
            (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ),
            2 ≤ L ∧ ω < R ∧ WaveAt α ε R R 1 L Ω c φ b p D C₂ C₁ CQ ω f Z ∧
            AtScale R (M+1) D CQ s H ∧ Canonical R M D CQ s H hL hω := by
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,b⟩ := Band.bump_exists hε
  have sc := h ε hε le_rfl
  refine ⟨R,ε,φ,b,sc,?_⟩
  intro M p
  have hp : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) (degree_ge (ballPower α (M+1)))
  obtain ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hd,hw⟩ := first_family sc b hp (M+1)
  refine ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hd,?_⟩
  filter_upwards [hw] with L hL
  obtain ⟨hl,ω,f,Z,s,H,hwave,hω,hR,ha⟩ := hL
  have hL' : 1 ≤ L := by linarith
  exact ⟨hL',ω,hω,f,Z,s,H,hl,hR,hwave,ha,ha.canonical hL' hω⟩

end GsqgSingular.Carrier.Lift
