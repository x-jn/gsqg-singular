/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLatePaths
public import GsqgSingular.CarrierStripLateBudget

@[expose] public section

/-!
# Bounds for the full moving carrier on every cap

The constants depend only on the frozen input data. The cap, the interval,
the grid and the observation map are chosen afterwards.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget LateGraph Propagator Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

namespace Allowance
variable {α ε Ω Q : ℝ} {p m : ℕ} {φ : ℝ → ℝ} {D : coefficientData} {Z : Coeff}
    {f : ℝ → ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : LateGraph.Moving)

theorem radius_le (hΩ : P.f ≤ Ω) (t : P.Time) : (square P).ρ t ≤ Ω :=
  (P.radius_bounds t).2.trans ((show P.f/16 ≤ P.f by linarith [P.fpos]).trans hΩ)

theorem amp_limit (hr : P.r₀ ≤ P.L^(-78:ℝ)) (t : P.Time) :
    |amp P t| ≤ P.L^(-78:ℝ) := (amp_bound P t).trans hr

theorem amplitude_small (hr : P.r₀ ≤ P.L^(-78:ℝ)) : P.r₀ ≤ 1 :=
  hr.trans (Real.rpow_le_one_of_one_le_of_nonpos P.large (by norm_num))

section
variable (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) (H : Region α ε P.f φ)
    (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ) (hp : 1 ≤ p) (hΩ : P.f ≤ Ω)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Entries p ε (P.L^(-40:ℝ)) Z D)
    (hr : P.r₀ ≤ P.L^(-78:ℝ)) (G : Capped.Grid) (K : ℝ)

include H res hp hΩ hd hc hr

theorem moving_bounds (O : Observation (domain ε) m X)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    PathBound P O (tailPath P G K m s.regular p) (tailCost 1 Ω p D m * P.L^2) ∧
    PathBound P O (tailPath P G K m (s.bundle_regular H) p) (charge p α Ω Q Ω D m) ∧
    PathBound P O (tailPath P G K m (s.prim_regular H) p) (charge p α Ω Q Ω D m / P.L^(-40:ℝ)) ∧
    PathBound P O (seriesPath P G K m (s.potential H) p) (nonlinearCharge p α Ω Q Ω D m) ∧
    PathBound P O (tailPath P G K m (s.line_regular H) p)
      (charge p α Ω Q Ω D m + nonlinearCharge p α Ω Q Ω D m) := by
  obtain ⟨hw,hb,hn,hl⟩ := late_bounds (integers G) m s H res hp P.fpos hΩ P.large hd hc hq
    (V := square P) (r := amp P) (fun _ => le_rfl) (radius_le P hΩ) (amp_weight P) (amp_limit P hr)
  have hμ := (scale_budget P.large).1
  refine ⟨tailPath_bounds P O G K _ _ H.small H.upper hw,
    tailPath_bounds P O G K _ _ H.small H.upper ?_,
    tailPath_bounds P O G K _ _ H.small H.upper ?_,
    seriesPath_bounds P O G K _ _ H.small H.upper hn,
    tailPath_bounds P O G K _ _ H.small H.upper hl⟩
  · exact (le_add_of_nonneg_right (mul_nonneg hμ.le (norm_nonneg _))).trans hb
  · exact (le_div_iff₀' hμ).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans hb)

theorem unweighted (m : ℕ) (V : Weights P.Time) (hV : ∀ t, V.ω t ≤ Ω)
    (hρ : ∀ t, V.ρ t ≤ Ω) (hw : ∀ t, V.w t = 1) :
    ‖wave V (integers G) m s.regular (amp P) p‖ ≤ totalCost Ω Ω p D m * P.L^(-78:ℝ) :=
  (strip_at_scale (integers G) m s H res hp hd hc hV (P.fpos.le.trans hΩ) hρ P.large hw
    (amp_limit P hr)).2.2

theorem unweighted_path (m : ℕ) (V : Weights P.Time) (hV : ∀ t, V.ω t ≤ Ω)
    (hρ : ∀ t, V.ρ t ≤ Ω) (hw : ∀ t, V.w t = 1)
    (v : Capped.Space G (ENNReal.ofReal K) V (domain ε) m)
    (he : ∀ i, Capped.coeff v i = Capped.coeff (seriesPath P G K m s.regular p) i) :
    ‖v‖ ≤ totalCost Ω Ω p D m * P.L^(-78:ℝ) := by
  have eq : v = lattice G (ENNReal.ofReal K) V m s.regular (amp P) p := by
    refine Capped.ext fun i => ?_
    rw [he i,seriesPath_coeff P G K m s.regular p H.small H.upper V i,lattice,toGrid_coeff]
  rw [eq,lattice]
  exact (toGrid_norm _).trans (unweighted P s H res hp hΩ hd hc hr G m V hV hρ hw)

end

theorem unweighted_small (Ω : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, totalCost Ω Ω p D m * L^(-78:ℝ) ≤ 1/128 := by
  simpa only [Real.rpow_zero,mul_one] using
    power_small (totalCost Ω Ω p D m) (by norm_num : (-78:ℝ) < 0)
      (by norm_num : (0:ℝ) < 1/128)

end Allowance
end GsqgSingular.Carrier.Lift
