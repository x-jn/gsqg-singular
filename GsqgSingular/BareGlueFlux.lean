/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueBalance

@[expose] public section

/-!
# Energy inequality with a compact cutoff moving in the given drift
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy EarlyKernel
open GlobalEnergy (axis step jet)
open PV.Convolution (component)
open FourierDeriv (divergence)
attribute [local instance] EarlyEnergy.planeHaar

variable {α d ν A B H h χ : ℝ} {f g p φ ψ π₀ : Field} {U : Point → Point}

def weightedRate (φ π₀ f p : Field) := π₀*f + φ*p

def charge (α d ν : ℝ) (U : Point → Point) (φ π₀ f g p : Field) :=
  weightedRate φ π₀ f p + advect U (φ*f) + ν • (φ * advect (Kd α d f) g)

theorem charge_point (v F t r : ℝ) (hv : v ∈ Icc 0 1) (ht : t ≤ 1)
    (hr : |r| ≤ h) : 2 * (v*F*(t*F+v*r)) ≤ 3*F^2 + h^2 := by
  have hs : v*t ≤ 1 := (mul_le_of_le_one_right hv.1 ht).trans hv.2
  have ha : |v*F| ≤ |F| := by
    rw [abs_mul,abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2
  have hb : |v*r| ≤ |h| := by
    rw [abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans (hr.trans (le_abs_self _))
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg F),
    sq_le_sq.mpr ha,sq_le_sq.mpr hb,sq_nonneg (v*F-v*r)]

theorem charge_local (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hw : ∀ x, φ x ∈ Icc 0 1)
    (hn : ∀ x, φ x ≠ 0 → ψ x = 1)
    (ht : ∀ x, φ x ≠ 0 → π₀ x + advect U φ x ≤ 1)
    (hr : ∀ x, φ x ≠ 0 → |p x + advect U f x + ν * advect (Kd α d f) g x| ≤ h)
    (x : Point) :
    2*((φ*f) x * charge α d ν U φ π₀ f g p x) ≤
      3*((ψ*f) x)^2 + h^2*ψ x^2 := by
  by_cases hx : φ x = 0
  · simp only [Pi.mul_apply,hx,zero_mul,mul_zero]
    positivity
  rw [charge,advect_mul hφ hf]
  simp only [weightedRate,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hn x hx,
    one_mul,one_pow,mul_one]
  exact le_trans (le_of_eq (by ring)) (charge_point (φ x) (f x) _ _ (hw x) (ht x hx) (hr x hx))


theorem charge_integral (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (htφ : HasCompactSupport φ)
    (hw : ∀ x, φ x ∈ Icc 0 1)
    (hψ : Test ψ) (hn : ∀ x, φ x ≠ 0 → ψ x = 1)
    (ht : ∀ x, φ x ≠ 0 → π₀ x + advect U φ x ≤ 1)
    (hr : ∀ x, φ x ≠ 0 → |p x + advect U f x + ν * advect (Kd α d f) g x| ≤ h)
    (hc : Continuous (charge α d ν U φ π₀ f g p)) :
    2*pair (φ*f) (charge α d ν U φ π₀ f g p) ≤
      3*area (ψ*f) + h^2*area ψ := by
  have hF : Test φ := ⟨hφ.continuous,htφ⟩
  have hA := ((hF.mul hf.continuous).int_mul hc).const_mul 2
  have hB := (hψ.mul hf.continuous).int_sq.const_mul 3
  have hC := hψ.int_sq.const_mul (h^2)
  unfold pair area
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add hB hC]
  exact integral_mono hA (hB.add hC) (charge_local hf hφ hw hn ht hr)

theorem area_mono (hf : Continuous f) (hφ : Test φ)
    (hw : ∀ x, φ x ∈ Icc 0 1) (hψ : Test ψ)
    (hn : ∀ x, φ x ≠ 0 → ψ x = 1) :
    area (φ*f) ≤ area (ψ*f) := by
  refine integral_mono (hφ.mul hf).int_sq (hψ.mul hf).int_sq ?_
  intro x
  apply sq_le_sq.mpr
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonneg (hw x).1]
  by_cases hx : φ x = 0
  · rw [hx]
    exact abs_nonneg _
  rw [hn x hx,abs_one]
  exact (hw x).2


def price (H α A : ℝ) := 3+2*H+16*H*cost α*A

theorem price_nonneg (ha : 1 < α) (hH : 0 ≤ H) (hA : 0 ≤ A) :
    0 ≤ price H α A := by
  have hc := cost_pos ha
  unfold price
  positivity

theorem flux (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hp : Continuous p)
    (hg : Cb 2 g A)
    (hφ : Cb 1 φ 1) (htφ : HasCompactSupport φ) (hw : ∀ x, φ x ∈ Icc 0 1)
    (hπ : Continuous π₀) (hψ : ContDiff ℝ 1 ψ) (htψ : HasCompactSupport ψ)
    (hn : ∀ x, φ x ≠ 0 → ∀ y, ‖x-y‖ ≤ d → ψ y = 1)
    (hu : ContDiff ℝ 1 U) (hdiv : ∀ x, divergence U x = 2*χ)
    (hχ : |χ| ≤ H) (hν : |ν| ≤ H)
    (ht : ∀ x, φ x ≠ 0 → π₀ x + advect U φ x ≤ 1)
    (hr : ∀ x, φ x ≠ 0 → |p x + advect U f x + ν * advect (Kd α d f) g x| ≤ h) :
    2*pair (φ*f) (weightedRate φ π₀ f p) ≤ price H α A * area (ψ*f) + h^2*area ψ := by
  have hφ' : ContDiff ℝ 1 φ := by simpa using hφ.reg
  have hF : Test φ := ⟨hφ'.continuous,htφ⟩
  have hG : Test ψ := ⟨hψ.continuous,htψ⟩
  have h₀ (x : Point) (hx : φ x ≠ 0) := hn x hx x (by simpa using hd.le)
  have h₁ : Continuous (weightedRate φ π₀ f p) :=
    (hπ.mul hf.continuous).add (hF.cont.mul hp)
  have h₂ := advect_continuous hu.continuous (show ContDiff ℝ 1 (φ*f) from hφ'.mul hf)
  have h₃ : Continuous (φ * advect (Kd α d f) g) :=
    hF.cont.mul (advect_continuous (velocity_continuous ha hb hd hf)
      (hg.reg.of_le (by norm_num)))

  have h₄ : Continuous (ν • (φ * advect (Kd α d f) g)) := continuous_const.mul h₃
  have h₅ : Continuous (weightedRate φ π₀ f p + advect U (φ*f)) := h₁.add h₂
  have h₆ : Continuous (charge α d ν U φ π₀ f g p) := h₅.add h₄
  have hi := charge_integral hf hφ' htφ hw hG h₀ ht hr h₆
  have hfg := hF.mul hf.continuous
  rw [charge,pair_add hfg h₅ h₄,pair_add hfg h₁ h₂,pair_smul,
    plane_transport hfg (hφ'.mul hf) hu hdiv] at hi
  have hs := local_commutator ha hb hd hf hφ htφ hg hψ htψ hn
  have hH := (abs_nonneg χ).trans hχ
  have hq := area_mono hf.continuous hF hw hG h₀
  have hχ' : χ * area (φ*f) ≤ H * area (ψ*f) :=
    mul_le_mul ((le_abs_self χ).trans hχ) hq (area_nonneg _) hH
  have hν' := mul_le_mul hν hs (abs_nonneg _) hH
  rw [← abs_mul] at hν'
  unfold price
  linarith only [hi,hχ',(abs_le.mp hν').1]

end GsqgSingular.BareGlue
