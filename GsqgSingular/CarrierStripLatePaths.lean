/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripAllowance
public import GsqgSingular.CarrierStripResponse

@[expose] public section

/-!
# Moving lattice paths from the carrier table

The cap K and the observation are arbitrary. The same coefficients give
both the entrywise bounds in the divided norm and the sharp early size.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph Propagator
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {ε : ℝ} {m p : ℕ} {K : ℝ} {G : Capped.Grid} {Z : Coeff}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Allowance
variable (P : LateGraph.Moving)

def PathBound (O : Observation (domain ε) m H) (v : P.Paths G K (domain ε) m)
    (C : ℝ) : Prop :=
  ‖v‖ ≤ P.r₀ * C ∧ P.sliceMass P.I v ≤ P.re * C ∧ P.Y O v ≤ cost P m * C

theorem bounds (O : Observation (domain ε) m H) (u : Strip (square P) G.measure ε m)
    (v : P.Paths G K (domain ε) m) (he : ∀ i, Capped.coeff v i = coeff u (G.freq i))
    {C : ℝ} (hc : ‖u‖ ≤ C) : PathBound P O v C := by
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hc P.rpos.le),
    le_trans ?_ (mul_le_mul_of_nonneg_left hc P.re_pos.le),
    (source P O u v he).trans (mul_le_mul_of_nonneg_left hc (cost_nonneg P m))⟩
  · refine hasSum_le ?_ (Capped.hasSum_weight v) ((first_mass u).mul_left P.r₀)
    intro i
    rw [he i]
    have hn := (square P).envelope_nonneg (G.freq i) (coeff u (G.freq i))
    exact P.weight_le (mul_nonneg P.rpos.le hn) (fun t => (work P K (G.freq i) _ t).trans
      (mul_le_mul_of_nonneg_right (allowance_upper P t) hn))
  · refine hasSum_le ?_ (P.slice_summable P.I v).hasSum ((first_mass u).mul_left P.re)
    intro i
    rw [he i]
    have hn := (square P).envelope_nonneg (G.freq i) (coeff u (G.freq i))
    apply P.slice_le (mul_nonneg P.re_pos.le hn)
    intro t ht
    exact (work P K (G.freq i) _ t).trans_eq (by rw [P.allowance_early ht.2])

def amp : C(P.Time, ℝ) :=
  ⟨fun t => P.r t,by unfold LateGraph.Moving.r amplitude; fun_prop⟩

theorem amp_weight (t : P.Time) : |amp P t|^2 ≤ (square P).w t := by
  change |P.r t|^2 ≤ P.allowance t ^ 2
  rw [abs_of_pos (P.r_pos _)]
  exact pow_le_pow_left₀ (P.r_pos _).le (P.r_mono (le_max_left _ _)) _

theorem amp_bound (t : P.Time) : |amp P t| ≤ P.r₀ :=
  (abs_of_pos (P.r_pos _)).trans_le (r_upper P t)

def seriesPath (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) : P.Paths G K (domain ε) m :=
  lattice G (ENNReal.ofReal K) P.W m hZ (amp P) p

def tailPath (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) : P.Paths G K (domain ε) m :=
  rest G (ENNReal.ofReal K) P.W m hZ (amp P) p


theorem seriesPath_coeff (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (V : Weights P.Time) (i : ℤ) :
    Capped.coeff (seriesPath P G K m hZ p) i =
      coeff (wave V (integers G) m hZ (amp P) p) (G.freq i) := by
  rw [seriesPath,lattice,toGrid_coeff]
  exact (Capped.atoms_eq (G := G)).mp
    (wave_transfer P.W V (integers G) m h₀ hε hZ (amp P) p) i

theorem tailPath_coeff (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (V : Weights P.Time) (i : ℤ) :
    Capped.coeff (tailPath P G K m hZ p) i =
      coeff (tail V (integers G) m hZ (amp P) p) (G.freq i) := by
  rw [tailPath,rest,lattice,lattice,← map_sub,toGrid_coeff]
  exact (Capped.atoms_eq (G := G)).mp
    (tail_transfer P.W V (integers G) m h₀ hε hZ (amp P) p) i

theorem tailPath_observe (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y (tailPath P G K m hZ p) =
      polynomial p Z (P.r t) x y - polynomial 1 Z (P.r t) x y :=
  rest_observe G _ _ m hZ (amp P) p t x y

theorem tailPath_bounds (O : Observation (domain ε) m H) (G : Capped.Grid) (K : ℝ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {C : ℝ} (hc : ‖tail (square P) (integers G) m hZ (amp P) p‖ ≤ C) :
    PathBound P O (tailPath P G K m hZ p) C :=
  bounds P O _ _ (tailPath_coeff P G K m hZ p h₀ hε _) hc

theorem seriesPath_bounds (O : Observation (domain ε) m H) (G : Capped.Grid) (K : ℝ)
    (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {C : ℝ} (hc : ‖wave (square P) (integers G) m hZ (amp P) p‖ ≤ C) :
    PathBound P O (seriesPath P G K m hZ p) C :=
  bounds P O _ _ (seriesPath_coeff P G K m hZ p h₀ hε _) hc

end Allowance
end GsqgSingular.Carrier.Lift
