/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPrimitiveNorm
public import GsqgSingular.CarrierStripScale
public import GsqgSingular.GraphLevelResponseSpatial

@[expose] public section

/-!
# All physical derivatives of the carrier tail

After evaluating at an arbitrary amplitude b, use the time allowance
b² and unit horizontal scale. The resulting bounds are for ordinary
real Fréchet derivatives in both spatial variables on the two bands.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {α ε ω μ ρ L b C : ℝ} {m p : ℕ} {Z : Coeff} {φ : ℝ → ℝ}
    {f : ℝ → ℂ} {D : coefficientData}

def fixed (hb : 0 < b) : Weights (Time.J 0) where
  ω := 1
  ρ := 0
  w := ContinuousMap.const _ (b^2)
  ω_pos _ := zero_lt_one
  ρ_nonneg _ := le_rfl
  w_pos _ := by change 0 < b^2; exact sq_pos_of_pos hb

def excess (p : ℕ) (Z : Coeff) (b : ℝ) : Field :=
  displacement p Z b - displacement 1 Z b

theorem fixed_column (hZ : ∀ j k, Regular ε (Z j k)) (hb : 0 < b)
    (p m : ℕ) (x : Point) (hx : x ∈ GraphLevel.Estimates.domain ε) :
    displacement p Z b x = GraphLevel.Estimates.rescale
      (Time.column (le_refl (0:ℝ)) (wave (fixed hb) mixed m hZ (ContinuousMap.const _ b) p) 0)
      0 ((fixed hb).ω ⟨0,left_mem_Icc.mpr le_rfl⟩) x := by
  let y : domain ε := ⟨x.2,bands_eq_domain ε ▸ (show x.2 ∈ GraphLevel.bands ε from hx.2)⟩
  let t : Time.J 0 := ⟨0,left_mem_Icc.mpr le_rfl⟩
  let r : C(Time.J 0,ℝ) := ContinuousMap.const _ b
  change (polynomial p Z b x.1 x.2).re =
    Time.column le_rfl (wave (fixed hb) mixed m hZ r p) 0 ((t,1*x.1),y)
  rw [one_mul,Time.column_eq le_rfl _ t x.1 y]
  exact congrArg Complex.re (sample_wave (fixed hb) mixed m hZ r p t x.1 y).symm


theorem fixed_bound (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) (hb : 0 < b)
    (hc : ‖tail (fixed hb) mixed m hZ (ContinuousMap.const _ b) p‖ ≤ C) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (2^m*b^2*C) (excess p Z b) := by
  let t : Time.J 0 := ⟨0,left_mem_Icc.mpr le_rfl⟩
  let r : C(Time.J 0,ℝ) := ContinuousMap.const _ b
  have hi := Time.rescaled_sub le_rfl h₀ hε (wave (fixed hb) mixed m hZ r p)
    (wave (fixed hb) mixed m hZ r 1) t
  apply (hi.enlarge (mul_le_mul_of_nonneg_left hc
    (by positivity : (0:ℝ) ≤ 2^m*b^2))).congr
  intro x hx
  exact congrArg₂ (· - ·) (fixed_column hZ hb p m x hx) (fixed_column hZ hb 1 m x hx)

theorem excess_bound (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hp : 1 ≤ p)
    (hd : ∀ j, ∀ z ∈ pairs p, 0 ≤ D j z) (hsize : Entries p ε (L^(-40:ℝ)) Z D)
    (hρ : 0 ≤ ρ) (hL : 1 ≤ L) (hb : 0 < b) (hb' : b ≤ L^(-78:ℝ)) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (2^m*b^2*(tailCost 1 ρ p D m * L^2)) (excess p Z b) := by
  apply fixed_bound s.regular H.small H.upper hb
  apply quadratic_at_scale mixed m s H res hp hd hsize (fun _ => le_rfl)
    zero_le_one (fun _ => hρ) hL
  · intro t
    change |b|^2 ≤ b^2
    rw [abs_of_pos hb]
  · intro t
    exact (abs_of_pos hb).trans_le hb'

theorem excess_formula (s : Solution α ε ω μ φ f p Z) (b : ℝ)
    (x : Point) (hy : x.2 ∈ domain ε) :
    excess p Z b x = displacement p Z b x - b * GraphKernel.firstWave f x := by
  rw [excess,Pi.sub_apply]
  congr 1
  rw [displacement,polynomial,Finset.Icc_self,Finset.sum_singleton,pow_one,
    s.first_wave x.1 hy,← Complex.ofReal_mul,Complex.ofReal_re]


theorem primitive_bound (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hp : 1 ≤ p) (hμ : 0 < μ) (hb : 0 < b) (hb' : b ≤ μ) (hρ : 0 ≤ ρ)
    (hc : finiteCost 2 p (1*μ) (fun j => formNorm ε ρ m m (bundle α ε ω φ p Z) j +
      μ * formNorm ε ρ m m (prim α ε ω μ φ p Z) j) ≤ C * μ^2) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (2^m*b^2*((1+1)^m*C)) (excess p (bundle α ε ω φ p Z) b) ∧
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (2^m*b^2*((1+1)^m*C/μ)) (excess p (prim α ε ω μ φ p Z) b) := by
  let r : C(Time.J 0,ℝ) := ContinuousMap.const _ b
  have hw (t) : |r t|^2 ≤ (fixed hb).w t := by
    change |b|^2 ≤ b^2
    rw [abs_of_pos hb]
  have hr (t) : |r t| ≤ μ := (abs_of_pos hb).trans_le hb'
  have hi := norm_tail_pair (W := fixed hb) (Ω := 1) (ρ := ρ) mixed m (s.bundle_regular H) (s.prim_regular H)
    H.small H.upper hp (fun _ => le_rfl) zero_le_one (fun _ => hρ) hμ hw hr hc
  constructor
  · exact fixed_bound (s.bundle_regular H) H.small H.upper hb
      ((le_add_of_nonneg_right (mul_nonneg hμ.le (norm_nonneg _))).trans hi)
  · apply fixed_bound (s.prim_regular H) H.small H.upper hb
    rw [le_div_iff₀' hμ]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hi

end GsqgSingular.Carrier.Lift
