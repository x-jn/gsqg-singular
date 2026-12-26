/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripDuty
public import GsqgSingular.CarrierStripTraces
public import GsqgSingular.CarrierWave

@[expose] public section

/-!
# The same solution on all first lattices

The constants are fixed before L. The radius, frequency and observation
interval can be chosen afterwards. Every vertical derivative is taken
from the same finite coefficient table.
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
set_option maxHeartbeats 1500000

variable {S α ε ω R L Ω c : ℝ} {m n p N : ℕ} {V : Weights (Time.J S)} {hN : 0 < N}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {r : C(Time.J S, ℝ)}
    {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}

def AtScale (R : ℝ) (m : ℕ) (D : coefficientData) (CQ : ℕ → ℕ → ℝ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ) : Prop :=
  ∀ (S : ℝ) (h : 0 ≤ S) (N : ℕ) (hN : 0 < N) (V : Weights (Time.J S))
      (r : C(Time.J S, ℝ)),
    (∀ t, V.ω t = ω) → (∀ t, V.ρ t ≤ ω/16) → (∀ t, V.w t = 1) →
    Grows h (ω*L^(-40:ℝ)) r → (∀ t, r t ∈ Icc 0 (L^(-78:ℝ))) →
    Spatial V hN h s.regular r f R L p D ∧ Dynamics V hN h m s H r R (CQ m m)

theorem first_at (sc : Band.Scales (α-1) R ε) {b : Band.Bump ε φ}
    (hp : 1 ≤ p) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hL : 1 ≤ L) (hsmall : totalCost R R p D m * L^(-78:ℝ) ≤ 1/32)
    (hwave : WaveAt α ε R R 1 L Ω c φ b p D C₂ C₁ CQ ω f Z) :
    ∃ (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ),
      0 < ω ∧ ω < R ∧ AtScale R m D CQ s H := by
  let _ : IsProbabilityMeasure (Band.density φ) := b.probability
  obtain ⟨H,hω,_,ht,_,_,hf,_,res,s,hsize,_,_,_,_,_,hs⟩ := hwave
  have hR := ht.upper.trans_lt (Band.kc_lt sc b.profile le_rfl)
  refine ⟨s,H,hω,hR,?_⟩
  intro S h N hN V r hω' hρ hw hg hr
  have h₁ (t) : |r t| ≤ L^(-78:ℝ) := by
    rw [abs_of_nonneg (hr t).1]
    exact (hr t).2
  have h₂ (t) : V.ρ t ≤ R := (hρ t).trans (by linarith)
  have hsp := first_spatial hN V h s H res hf hp hd hsize sc.large.le hL
    (fun t => (hω' t).trans_le hR.le) h₂ hw h₁
  have h₀ := (scale_budget hL).2.1.le
  obtain ⟨_,_,hi,hu,hv⟩ := (hs _ ⟨h₀,le_rfl⟩).1 m m
  exact ⟨hsp,first_dynamics hN m s H res hf hL hR.le hω' h₂ hw hg h₁
    ((hsp m).1.trans hsmall) (fun t x y hy => ((hs _ (hr t)).2 x y hy).2.1)
    hi (hu.trans hv)⟩

theorem AtScale.exponential {s : Solution α ε ω (L^(-40:ℝ)) φ f p Z}
    {H : Region α ε ω φ} (d : AtScale R m D CQ s H)
    (hL : 1 ≤ L) (h : 0 ≤ S) (hN : 0 < N) (V : Weights (Time.J S))
    (hω : ∀ t, V.ω t = ω) (hρ : ∀ t, V.ρ t ≤ ω/16) (hw : ∀ t, V.w t = 1) :
    let r := Lift.exponential S (ω*L^(-40:ℝ)) (L^(-78:ℝ))
    r ⟨S,right_mem_Icc.mpr h⟩ = L^(-78:ℝ) ∧
    (∀ t, 0 < r t) ∧ Spatial V hN h s.regular r f R L p D ∧
    Dynamics V hN h m s H r R (CQ m m) := by
  intro r
  have hp := (scale_budget hL).2.1
  have hr (t : Time.J S) : 0 < r t := mul_pos hp (Real.exp_pos _)
  refine ⟨?_,hr,d S h N hN V r hω hρ hw (grows_exponential h _ _) ?_⟩
  · change L^(-78:ℝ) * Real.exp (ω*L^(-40:ℝ)*(S-S)) = _
    rw [sub_self,mul_zero,Real.exp_zero,mul_one]
  · intro t
    exact ⟨(hr t).le,(le_abs_self _).trans
      (exponential_bound hp.le (mul_nonneg H.scale (scale_budget hL).1.le) t)⟩

theorem first_family (sc : Band.Scales (α-1) R ε) (b : Band.Bump ε φ)
    (hp : 1 ≤ p) (m : ℕ) :
    ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ (∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) ∧
      ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
        ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff)
          (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ),
          WaveAt α ε R R 1 L Ω c φ b p D C₂ C₁ CQ ω f Z ∧
          0 < ω ∧ ω < R ∧ AtScale R m D CQ s H := by
  obtain ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hd,hw⟩ := Carrier.wave sc b hp
    (B := 1) le_rfl sc.Rpos.le
  refine ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hd,?_⟩
  filter_upwards [hw,eventually_ge_atTop (2:ℝ),
    power_small (totalCost R R p D m) (by norm_num : (-78:ℝ)<0)
      (by norm_num : (0:ℝ)<1/32)] with L h₁ h₂ h₃
  rw [Real.rpow_zero,mul_one] at h₃
  obtain ⟨hL,ω,f,Z,hwave⟩ := h₁
  obtain ⟨s,H,h⟩ := first_at sc hp hd hL h₃ hwave
  exact ⟨h₂,ω,f,Z,s,H,hwave,h⟩

end GsqgSingular.Carrier.Lift
