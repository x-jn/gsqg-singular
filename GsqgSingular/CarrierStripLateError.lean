/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLate
public import GsqgSingular.CarrierStripLateDefect
public import GsqgSingular.CarrierStripSigns

@[expose] public section

/-!
# The moving remainder in the actual source norm

All caps share the same omitted series and the same physical potential.
The error is the full potential minus its degree-p truncation.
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
set_option maxHeartbeats 1400000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε μ Ω C : ℝ} {p m : ℕ} {φ : ℝ → ℝ} {D : coefficientData} {Z : Coeff} {f : ℝ → ℂ}
    {G : Capped.Grid} {K : ℝ≥0∞} {V W : Weights T}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem observe_of_coeff {u : Strip V G.measure ε m}
    (v : Capped.Space G K W (domain ε) m)
    (he : ∀ i, Capped.coeff v i = coeff u (G.freq i))
    (t : T) (x : ℝ) (y : domain ε) :
    Capped.observe G K W m t x y v = sample V G.measure m t x y u := by
  rw [← toGrid_observe (K := ∞) u]
  simp only [Capped.observe,ContinuousLinearMap.comp_apply]
  rw [← (Capped.synth_hasSum _ _ _).tsum_eq,← (Capped.synth_hasSum _ _ _).tsum_eq]
  congr 1
  apply tsum_congr
  intro i
  rw [Capped.wave,Capped.wave,toGrid_coeff,he i]

namespace Allowance
variable (P : LateGraph.Moving)

def MovingError (G : Capped.Grid) (s : Solution α ε P.f μ φ f p Z)
    (H : Region α ε P.f φ) (e : Strip (square P) G.measure ε m) (C : ℝ) : Prop :=
  TrueError G (square P) s H (amp P) e ∧ ‖e‖ ≤ C * (1/P.L^38)^(p-1)

section
variable {P} {s : Solution α ε P.f μ φ f p Z} {H : Region α ε P.f φ}
    {e : Strip (square P) G.measure ε m} (he : MovingError P G s H e C)
include he

theorem MovingError.signs (K : ℝ) (h : P.r₀ ≤ 1) :
    Signs 1 (path P G K ε m h e) :=
  signs_of_coeff _ (path_coeff P h e) he.1.2.1 he.1.2.2.1

theorem MovingError.bound (K : ℝ) (h : P.r₀ ≤ 1) (O : Observation (domain ε) m X) :
    PathBound P O (path P G K ε m h e) (C * (1/P.L^38)^(p-1)) :=
  bounds P O e _ (path_coeff P h e) he.2

theorem MovingError.observe (K : ℝ) (h : P.r₀ ≤ 1)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y (path P G K ε m h e) =
      (potentialChange α P.f φ p Z (P.r t) x y:ℂ) -
        polynomial p (bundle α ε P.f φ p Z) (P.r t) x y :=
  (observe_of_coeff _ (path_coeff P h e) t x y).trans (he.1.2.2.2 t x y)

end

theorem moving_error (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ (P : LateGraph.Moving), P.L = L → P.f ≤ Ω → P.r₀ ≤ P.L^(-78:ℝ) →
      ∀ {f : ℝ → ℂ} {Z : Coeff} (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
        (H : Region α ε P.f φ),
      Resolves α ε P.f (P.L^(-40:ℝ)) φ →
      Band.SmoothWave ε φ (α-1) P.f (P.L^(-40:ℝ)) f →
      Entries p ε (P.L^(-40:ℝ)) Z D →
      ∀ G : Capped.Grid, ∃ e : Strip (square P) G.measure ε m, MovingError P G s H e C := by
  obtain ⟨C,hc⟩ := uniform_error α Ω b m hp hd
  refine ⟨C,?_⟩
  filter_upwards [hc] with L hl
  intro P hL hΩ hr f Z s H res hf hsize G
  subst L
  exact hl s H res hf hsize hΩ G (square P) (amp P) (fun _ => le_rfl)
    (radius_le P hΩ) (amp_weight P) (amp_limit P hr)

end Allowance
end GsqgSingular.Carrier.Lift
