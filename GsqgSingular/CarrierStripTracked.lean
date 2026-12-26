/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModes
public import GsqgSingular.LateIterationTracked

@[expose] public section

/-!
# Continuity on the common interval

For a fixed coefficient table the moving left endpoint, growth and
terminal amplitude may all vary continuously. The finite set of
horizontal frequencies is independent of these parameters.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph LateIteration
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

namespace Allowance
variable {ε : ℝ} {Z : Coeff} {σ : ℂ} (P : LateGraph.Moving)
    (G : Capped.Grid) (K : ℝ) (m : ℕ) (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ)

theorem shellPath_parity (he : TableSigns σ Z) :
    Parity σ (shellPath P G K m hZ j) := by
  obtain ⟨ha,hb⟩ := shellPath_signs P G K m hZ j he
  exact ⟨ha,fun i t y => hb t i y y.property⟩

theorem shellPath_smul_parity (he : TableSigns σ Z) (b : ℝ) :
    Parity σ ((b:ℂ) • shellPath P G K m hZ j) := by
  obtain ⟨ha,hb⟩ := shellPath_parity P G K m hZ j he
  constructor
  · intro i t y
    simp only [Capped.coeff_smul,_root_.smul_apply,value_smul,Pi.smul_apply,
      smul_eq_mul,map_mul,Complex.conj_ofReal,ha i t y]
  intro i t y
  simp only [Capped.coeff_smul,_root_.smul_apply,value_smul,Pi.smul_apply,
    smul_eq_mul,hb i t y]
  ring

def modeSet : Set ℤ := G.freq ⁻¹' ((fun k : ℤ => (k:ℝ)) '' (shell j : Set ℤ))

theorem modeSet_finite : (modeSet G j).Finite :=
  ((shell j).finite_toSet.image (fun k : ℤ => (k:ℝ))).preimage G.freq_injective.injOn


theorem shellPath_off (i : ℤ) (hi : i ∉ modeSet G j) :
    Capped.coeff (shellPath P G K m hZ j) i = 0 := by
  have h₀ : shellJet m hZ j (G.freq i) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact ite_eq_right (fun he => hi ⟨k,hk,he.symm⟩)
  refine ContinuousMap.ext fun t => ?_
  rw [shellPath_eq,h₀,smul_zero]
  rfl

variable (I : Set ℝ) [CompactSpace I] {X : Type*} [TopologicalSpace X]
    (Q : X → LateGraph.Moving)
    (ha : Continuous fun x => (Q x).a)
    (hr : Continuous fun x => (Q x).r₀)
    (hh : Continuous fun x => (Q x).h)

include ha hr hh

theorem shellPath_tracked :
    Tracked I (fun x => shellPath (Q x) G K m hZ j) := by
  apply tracked_finite (modeSet_finite G j)
    (fun x i hi => shellPath_off (Q x) G K m hZ j i hi)
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [ContinuousMap.comp_apply,shellPath_eq,clamp,ContinuousMap.coe_mk,
    coe_projIcc,Moving.r,Propagator.amplitude]
  have htime : Continuous (fun z : X × I => max (Q z.1).a (min 0 (z.2:ℝ))) :=
    (ha.comp continuous_fst).max (continuous_const.min (continuous_subtypeVal.comp continuous_snd))
  have hrad : Continuous (fun z : X × I => (Q z.1).r₀ *
      Real.exp ((Q z.1).h * max (Q z.1).a (min 0 (z.2:ℝ)))) :=
    (hr.comp continuous_fst).mul (Real.continuous_exp.comp ((hh.comp continuous_fst).mul htime))
  exact ((Complex.continuous_ofReal.comp hrad).pow j).smul
    (continuous_const (y := shellJet m hZ j (G.freq i)))

theorem shellPath_smul_tracked {b : X → ℂ} (hb : Continuous b) :
    Tracked I (fun x => b x • shellPath (Q x) G K m hZ j) := by
  apply tracked_finite (modeSet_finite G j)
  · intro x i hi
    rw [Capped.coeff_smul,shellPath_off (Q x) G K m hZ j i hi]
    exact ContinuousMap.ext fun _ => smul_zero (A := Jet (domain ε) m) (b x)
  intro i
  have hc := (shellPath_tracked G K m hZ j I Q ha hr hh).coefficient i
  simp_rw [Capped.coeff_smul]
  exact hb.smul hc

end Allowance
end GsqgSingular.Carrier.Lift
