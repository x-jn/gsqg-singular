/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseFirst

@[expose] public section

/-!
# Coefficient paths for the forced linear graph equation

The full-plane linearization acts at the current frequency. The input
is a potential, so its horizontal derivative carries this same frequency.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)
open Time (J)

variable {S ε : ℝ} {m n N : ℕ} {hN : 0 < N} {V : Weights (J S)}
    {D : Family ε m} {φ : ℝ → ℝ} {μ : Measure ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000

theorem plane_forced_coeff (R : D.TorusResponse V μ)
    (h : 0 ≤ S) (hφ : Band.Bump ε φ) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hn : n+1 ≤ m) (z F : Strip V μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : J S) (y : domain ε),
      Time.read h y (coeff (Time.scaledX hn (R.plane.L z + F)) k) t =
        GraphKernel.generator D.α φ (V.ω t*k) (value 0 (coeff z k t)) y +
          Complex.I * ↑(V.ω t*k) * coord (domain ε) m 0 (coeff F k t) y := by
  filter_upwards [R.plane.frozen hφ hc hχ hq z,
    diff_coeff (by omega : 0+n+1 ≤ m) (R.plane.L z+F),coeff_add (R.plane.L z) F]
    with k hf hd ha
  intro t y
  rw [Time.read_mem,Time.scaledX,hd t,pow_one,map_smul,smul_apply,coord_derivativeCLM]
  change (↑(k * V.ω t) * Complex.I) * coord (domain ε) m 0 (coeff (R.plane.L z + F) k t) y = _
  rw [ha,Pi.add_apply,add_apply,map_add,add_apply,hf t y, mul_comm k,mul_comm _ Complex.I,mul_add]
  rfl

theorem follows_iff_values (R : D.TorusResponse V μ)
    (h : 0 ≤ S) (hφ : Band.Bump ε φ) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hn : n+1 ≤ m) (z F : Strip V μ ε m) :
    Time.Follows h z (Time.scaledX hn (R.plane.L z + F)) ↔
    ∀ᵐ k ∂μ, ∀ (t : J S) (y : domain ε), HasDerivWithinAt (Time.read h y (coeff z k))
      (GraphKernel.generator D.α φ (V.ω t*k) (value 0 (coeff z k t)) y +
        Complex.I * ↑(V.ω t*k) * coord (domain ε) m 0 (coeff F k t) y) (J S) t := by
  have he := R.plane_forced_coeff h hφ hq hc hχ hn z F
  constructor
  · intro hd
    filter_upwards [hd,he] with k hk heq
    intro t y
    rw [← heq t y]
    exact hk t y
  · intro hd
    filter_upwards [hd,he] with k hk heq
    intro t y
    rw [heq t y]
    exact hk t y

theorem follows_iff_atoms (R : D.TorusResponse V (Mixed.first N hN))
    (h : 0 ≤ S) (hφ : Band.Bump ε φ) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hn : n+1 ≤ m) (z F : Strip V (Mixed.first N hN) ε m) :
    Time.Follows h z (Time.scaledX hn (R.plane.L z + F)) ↔
    ∀ (i : ℤ) (t : J S) (y : domain ε), HasDerivWithinAt (Time.read h y (coeff z ((i:ℝ)/N)))
      (GraphKernel.generator D.α φ (V.ω t*((i:ℝ)/N)) (value 0 (coeff z ((i:ℝ)/N) t)) y +
        Complex.I * ↑(V.ω t*((i:ℝ)/N)) * coord (domain ε) m 0 (coeff F ((i:ℝ)/N) t) y)
      (J S) t := by
  rw [R.follows_iff_values h hφ hq hc hχ hn z F]
  exact Mixed.ae_atoms_iff (g := Mixed.firstGrid N hN)

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
