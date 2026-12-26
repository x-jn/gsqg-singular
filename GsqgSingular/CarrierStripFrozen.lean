/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLateError
public import GsqgSingular.CarrierStripCapped

@[expose] public section

/-!
# The exact frozen source on the moving interval

The ordinary source is the sum of the frozen linear contribution and
the full frozen nonlinear contribution minus the actual omitted series.
Both identities below are at the level of the Fourier coefficients.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget LateGraph Propagator
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

namespace Allowance
variable {α ε μ Ω Q C : ℝ} {p m : ℕ} {φ : ℝ → ℝ} {D : coefficientData} {Z : Coeff}
    {f : ℝ → ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ)

def freeze : Weights P.Time where
  ω := ContinuousMap.const _ P.f
  ρ := P.W.ρ
  w := 1
  ω_pos _ := P.fpos
  ρ_nonneg := P.W.ρ_nonneg
  w_pos _ := zero_lt_one

theorem freeze_w (t : P.Time) : (freeze P).w t ≤ 1 := le_rfl

theorem freeze_ω (t : P.Time) : (freeze P).ω t = P.f := rfl

theorem freeze_input (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ) (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hp : 1 ≤ p) (hΩ : P.f ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))
    (hs : totalCost Ω Ω p D m * P.L^(-78:ℝ) ≤ 1/32) :
    ‖wave (freeze P) (integers G) m s.regular (amp P) p‖ ≤ 1/32 :=
  (unweighted P s H res hp hΩ hd hc hr G m (freeze P) (fun _ => hΩ)
    (radius_le P hΩ) (fun _ => rfl)).trans hs

variable (s : Solution α ε P.f μ φ f p Z) (H : Region α ε P.f φ)
    (h : P.r₀ ≤ 1) (e : Strip (square P) G.measure ε m)

def fullNonlinear :=
  seriesPath P G K m (s.potential H) p + path P G K ε m h e

theorem fullNonlinear_eq :
    fullNonlinear P G K s H h e =
      path P G K ε m h (wave (square P) (integers G) m (s.potential H) (amp P) p + e) := by
  rw [fullNonlinear,map_add]
  congr 1
  refine Capped.ext fun i => ?_
  rw [path_coeff,seriesPath_coeff P G K m (s.potential H) p H.small H.upper (square P)]

theorem fullNonlinear_bound (O : Observation (domain ε) m X) {B : ℝ}
    (hu : ‖wave (square P) (integers G) m (s.potential H) (amp P) p‖ ≤ B)
    (he : MovingError P G s H e C) :
    PathBound P O (fullNonlinear P G K s H h e) (B + C * (1/P.L^38)^(p-1)) := by
  rw [fullNonlinear_eq]
  exact bounds P O _ _ (path_coeff P h _) ((norm_add_le ..).trans (add_le_add hu he.2))

theorem source_split :
    tailPath P G K m (s.bundle_regular H) p =
      tailPath P G K m (s.line_regular H) p +
        (fullNonlinear P G K s H h e - path P G K ε m h e) := by
  rw [fullNonlinear,add_sub_cancel_right]
  unfold tailPath rest seriesPath lattice
  simp only [← map_sub,← map_add]
  exact congrArg _ (bundle_tail P.W (integers G) m s H (amp P))


theorem frozen_linear_entry (hm : 0 < m) (i : ℤ) (t : P.Time) (y : domain ε) :
    coord (domain ε) m 0 (Capped.coeff (tailPath P G K m (s.line_regular H) p) i t) y =
      GraphKernel.frozen α φ (P.f * G.freq i)
        (value 0 (Capped.coeff (tailPath P G K m s.regular p) i t)) y := by
  obtain ⟨Q',hq⟩ := GraphKernel.signed_profileJet H.profile m
  let B := H.data hm hq
  obtain ⟨A⟩ := B.response_exists (freeze P) (Horizontal.first_sum G.N G.positive) (freeze_w P)
  have ha := A.frozen H.profile rfl rfl rfl
    (tail (freeze P) (integers G) m s.regular (amp P) p)
  rw [tailPath_coeff P G K m _ p H.small H.upper (freeze P),
    tailPath_coeff P G K m _ p H.small H.upper (freeze P),
    ← frozen_tail (integers G) A s H rfl rfl rfl rfl (freeze_ω P) (amp P)]
  exact (Capped.ae_iff (G := G)).mp ha i t y


theorem frozen_nonlinear_entry (res : Resolves α ε P.f μ φ)
    (hf : Band.SmoothWave ε φ (α-1) P.f μ f)
    (hu : ‖wave (freeze P) (integers G) m s.regular (amp P) p‖ ≤ 1/32)
    (he : MovingError P G s H e C) (B : KernelData ε m)
    (hα : B.α = α) (hc : B.c = GraphKernel.greenConstant α) (hχ : B.χ = fun _ => 1)
    (hq : B.q = fun y => (GraphLevel.signedDensity φ y : ℂ)) (i : ℤ) :
    Capped.coeff (fullNonlinear P G K s H h e) i =
      Capped.coeff (((Capped.graph G (freeze P) B (freeze_w P)).nonlinear (ENNReal.ofReal K)).sum
        (lattice G (ENNReal.ofReal K) (freeze P) m s.regular (amp P) p)) i := by
  obtain ⟨A⟩ := B.response_exists (freeze P) (Horizontal.first_sum G.N G.positive) (freeze_w P)
  have ht := he.1.transfer A res hf hα hc hχ hq (freeze_w P) (freeze_ω P) hu
  rw [capped_nonlinear (ENNReal.ofReal K) A (freeze_w P) s H hα hc hχ hq (freeze_ω P)
      (amp P) res hf hu,
    fullNonlinear,Capped.coeff_add,Capped.coeff_add,path_coeff,
    (Capped.atoms_eq (G := G)).mp ht i,seriesPath_coeff P G K m _ p H.small H.upper (freeze P),
    lattice,toGrid_coeff,toGrid_coeff]

end Allowance
end GsqgSingular.Carrier.Lift
