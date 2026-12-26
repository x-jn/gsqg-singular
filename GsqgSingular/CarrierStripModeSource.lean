/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModes

@[expose] public section

/-!
# The exact source at each homogeneous degree

The frozen frequency for a mode at lattice index i is f times
the grid frequency. The nonlinear term includes the zero mode.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

namespace Allowance
variable {α ε μ : ℝ} {p : ℕ} {φ : ℝ → ℝ} {Z : Coeff} {f : ℝ → ℂ}
    (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε P.f μ φ f p Z) (H : Region α ε P.f φ) (j : ℕ)

theorem shell_bundle :
    shellPath P G K m (s.bundle_regular H) j =
      shellPath P G K m (s.line_regular H) j + shellPath P G K m (s.potential H) j := by
  obtain ⟨ha,hb⟩ := domain_geometry H.small H.upper
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  apply coord_zero_injective _ m ha hb
  refine ContinuousMap.ext fun y => ?_
  rw [← value_inside _ y.property,← value_inside _ y.property,
    Capped.coeff_add,add_apply,value_add,Pi.add_apply,
    shellPath_entry,shellPath_entry,shellPath_entry]
  unfold harmonic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp [bundle,mul_add]

theorem shell_linear_entry (hm : 0 < m) (i : ℤ) (t : P.Time) (y : domain ε) :
    coord (domain ε) m 0 (Capped.coeff (shellPath P G K m (s.line_regular H) j) i t) y =
      GraphKernel.frozen α φ (P.f * G.freq i)
        (value 0 (Capped.coeff (shellPath P G K m s.regular j) i t)) y := by
  let V : Weights P.Time :=
    { ω := ContinuousMap.const _ P.f
      ρ := P.W.ρ
      w := 1
      ω_pos := fun _ => by change 0 < P.f; exact P.fpos
      ρ_nonneg := P.W.ρ_nonneg
      w_pos := fun _ => zero_lt_one }
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet H.profile m
  let B := H.data hm hq
  obtain ⟨A⟩ := B.response_exists V (Horizontal.first_sum G.N G.positive) (fun _ => le_rfl)
  have h₁ := A.frozen H.profile rfl rfl rfl
    (shellWave V (integers G) m s.regular (amp P) j)
  have h₂ : A.L (shellWave V (integers G) m s.regular (amp P) j) =
      shellWave V (integers G) m (s.line_regular H) (amp P) j := by
    rw [shellWave,shellWave,map_sum]
    exact Finset.sum_congr rfl fun k _ =>
      linear_atom (integers G) A s H rfl rfl rfl rfl (fun _ => rfl) (amp P) j k
  rw [h₂] at h₁
  rw [shellPath_coeff P G K m _ j V,shellPath_coeff P G K m _ j V]
  exact (Capped.ae_iff (G := G)).mp h₁ i t y

end Allowance
end GsqgSingular.Carrier.Lift
