/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSmall
public import GsqgSingular.FirstGraphParity
public import GsqgSingular.CarrierStripProject
public import GsqgSingular.CarrierStripTraces

@[expose] public section

/-!
# The finite carrier in the first-lattice norms
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Carrier (Coeff Regular)
open Carrier.Lift (wave Reflected)
open Horizontal.KernelData (Hermitian)

variable (p : Scale) {G : Grid} {ε : ℝ} {M : ℕ} {Z : Coeff}
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(p.J,ℝ))

def carrier (G : Grid) (M : ℕ) (hZ : ∀ j k, Regular ε (Z j k)) (r : C(p.J,ℝ)) (q : ℕ) :
    p.Layer G ε M :=
  wave p.W (Carrier.Lift.first _ G.positive) M hZ r q

theorem carrier_higher (G : Grid) (M q : ℕ) :
    p.higher (p.carrier G M hZ r q) (p.carrier G (2*M+1) hZ r q) := by
  intro i t y
  have he (m : ℕ) : value 0 (p.raw (p.carrier G m hZ r q) i t) y =
      Carrier.Lift.profile Z (r t) q (G.freq i) y :=
    Mixed.ae_atoms_iff.mp
      (Carrier.Lift.coeff_wave p.W (Carrier.Lift.first _ G.positive) m hZ r q) i t y
  exact (he M).trans (he (2*M+1)).symm

theorem carrier_harmonic (hε : 0 < ε) (hε' : ε ≤ 1/10) (G : Grid) (M : ℕ) :
    p.Harmonic (p.carrier G M hZ r 1) := by
  intro j hj
  apply Carrier.Lift.zero_of_values hε hε'
  intro t y
  have ha : G.freq j ≠ 1 := fun h => hj (by rw [h,abs_one])
  have hb : G.freq j ≠ -1 := fun h => hj (by rw [h,abs_neg,abs_one])
  have he : value 0 (p.raw (p.carrier G M hZ r 1) j t) y =
      (if G.freq j = 1 then (r t:ℂ) * Z 1 1 y else 0) +
      (if G.freq j = -1 then (r t:ℂ) * Z 1 (-1) y else 0) :=
    Mixed.ae_atoms_iff.mp
      (Carrier.Lift.coeff_one p.W (Carrier.Lift.first _ G.positive) M hZ r) j t y
  rwa [ite_eq_right ha,ite_eq_right hb,add_zero] at he

theorem symmetric_of_reflected {u : p.Layer G ε M} {c : ℂ}
    (h : Hermitian u) (hr : Reflected c u) : u ∈ p.symmetric c G ε M := by
  intro i t y
  unfold raw
  rw [G.freq_neg]
  exact ⟨(Mixed.ae_atoms_iff.mp h) i t y,(Mixed.ae_atoms_iff.mp hr) i t y⟩

def highCap (lo : ℝ) (M : ℕ) := ((M:ℝ)+1) * (1+lo⁻¹)^M

theorem highCap_pos {lo : ℝ} (hlo : 0 < lo) (M : ℕ) : 0 < highCap lo M := by
  unfold highCap
  positivity

theorem highNorm_cap (M : ℕ) {lo : ℝ} (hlo : 0 < lo) (hl : lo ≤ p.l)
    {x B : ℝ} (hv : x ≤ B) (hx : 0 ≤ p.highFactor M * x) :
    p.highFactor M * x ≤ highCap lo M * B :=
  mul_le_mul (p.low_cost hlo hl M) hv
    (nonneg_of_mul_nonneg_right hx (p.highFactor_pos M)) (highCap_pos hlo M).le

open PacketBudget (coefficientData)
open Carrier.Lift (leadCost tailCost totalCost Spatial)

def fullCap (lo U : ℝ) (q : ℕ) (d : coefficientData) (M : ℕ) :=
  highCap lo M * totalCost U U q d (2*M+1)

def pairCap (lo U : ℝ) (d : coefficientData) (M : ℕ) :=
  highCap lo M * leadCost U U (2*M+1) d

def tailCap (lo U : ℝ) (q : ℕ) (d : coefficientData) (M : ℕ) :=
  highCap lo M * tailCost U U q d (2*M+1)

def unitCap (D : KernelData ε M) := ((M:ℝ)+2) *
  ((((0:ℕ):ℝ)+3)^M * Capped.Strong.kernelCost D (0+2))

def slopeThreshold (D : KernelData ε M) (lo U κ : ℝ) (q : ℕ) (d : coefficientData) :=
  8 * (κ * (seriesCost M * (unitCap D *
    (pairCap lo U d M + tailCap lo U q d M + 16*fullCap lo U q d M^2))))

variable {U lo L : ℝ} {q : ℕ} {d : coefficientData}

set_option maxHeartbeats 3000000 in
theorem cap_slope {u : ℝ → ℂ} {κ : ℝ} (G : Grid)
    (D : Family ε M) (hlo : 0 < lo) (hl : lo ≤ p.l) (hU : 0 ≤ U)
    (hκ : 0 ≤ κ) (hF : fullCap lo U q d M ≤ p.L)
    (hL : 128 ≤ p.L) (hT : slopeThreshold D.toKernelData lo U κ q d ≤ p.L)
    (hs : Spatial p.W G.positive p.duration.le hZ r u U p.L q d) :
    let v := p.carrier G (2*M+1) hZ r q
    let a := p.carrier G (2*M+1) hZ r 1
    8 * p.highNorm v ≤ 1/2 ∧ κ * p.slope D v a ≤ 1/8 := by
  intro v a
  obtain ⟨hz,hx,hy,_⟩ := hs (2*M+1)
  have hV : p.highNorm v ≤ fullCap lo U q d M * p.L^(-78:ℝ) := by
    rw [fullCap,mul_assoc]
    exact p.highNorm_cap M hlo hl hz (p.highNorm_nonneg v)
  constructor
  · have hV' := hV.trans (amplitude_margin p.one_le hF)
    have h₀ := hV'.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) hL)
    linarith only [h₀]
  · refine p.small_slope D (X := pairCap lo U d M) (Y := tailCap lo U q d M)
      hκ ?_ ?_ ?_ hV hT
    · rw [pairCap,mul_assoc]
      exact p.highNorm_cap M hlo hl hx (p.highNorm_nonneg a)
    · rw [tailCap,mul_assoc (highCap lo M) _ (p.L^2),mul_assoc (highCap lo M)]
      exact p.highNorm_cap M hlo hl hy (p.highNorm_nonneg (v-a))
    · exact mul_nonneg (highCap_pos hlo M).le (Carrier.Lift.tailCost_nonneg hU _ _ _ _)

theorem cap_carrier {u : ℝ → ℂ} (G : Grid) (M : ℕ)
    (hF : totalCost U U q d M ≤ p.L) (hL : 128 ≤ p.L)
    (hs : Spatial p.W G.positive p.duration.le hZ r u U p.L q d) :
    ‖p.carrier G M hZ r q‖ ≤ 1/64 ∧
      p.carrier G M hZ r q ∈ p.symmetric (-1) G ε M := by
  obtain ⟨hw,_,_,hh,_,ho,_⟩ := hs M
  have h₀ := (hw.trans (amplitude_margin p.one_le hF)).trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) hL)
  exact ⟨h₀.trans (by norm_num), p.symmetric_of_reflected hh ho⟩

end GsqgSingular.FirstGraph.Scale
