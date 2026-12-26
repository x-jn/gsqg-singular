/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLatePaths
public import GsqgSingular.CarrierStripSigns
public import GsqgSingular.CarrierStripTail

@[expose] public section

/-!
# Actual homogeneous paths on the moving grid

The same vertical jet table is used before and after changing weights.
In particular the time dependence of a degree j term is scalar.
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
set_option maxHeartbeats 1300000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {m n p j : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {σ : ℂ}

def shellJet (m : ℕ) (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ) (l : ℝ) :=
  ∑ k ∈ shell j, if l = (k:ℝ) then jet m (hZ j k) else 0

theorem shell_on_grid (G : Capped.Grid) (V : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (j : ℕ) (i : ℤ) (t : T) :
    coeff (shellWave V (integers G) m hZ r j) (G.freq i) t =
      (r t:ℂ)^j • shellJet m hZ j (G.freq i) := by
  have he := coeff_sum (shell j) (fun k => atom V (integers G) k (pulse m r j (hZ j k)))
  rw [shellWave,(Capped.atoms_eq (G := G)).mp he i,
    Finset.sum_apply,sum_at m,shellJet,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(Capped.atoms_eq (G := G)).mp (coeff_atom V (integers G) k (pulse m r j (hZ j k))) i,spike_eq]
  split
  · rfl
  · simp

theorem shellJet_value (m : ℕ) (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ)
    (l : ℝ) (y : domain ε) :
    value 0 (shellJet m hZ j l) y = harmonic Z 1 j l y := by
  rw [value_inside _ y.property]
  change coordCLM (domain ε) m 0 y (shellJet m hZ j l) = _
  rw [shellJet,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · change coord (domain ε) m 0 (jet m (hZ j k)) y = _
    rw [← value_inside _ y.property,jet_value]
    simp
  · exact map_zero _

namespace Allowance
variable (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ)

def shellPath : P.Paths G K (domain ε) m :=
  toGrid G (ENNReal.ofReal K) P.W ε m (shellWave P.W (integers G) m hZ (amp P) j)

theorem shellPath_eq (i : ℤ) (t : P.Time) :
    Capped.coeff (shellPath P G K m hZ j) i t =
      (P.r t:ℂ)^j • shellJet m hZ j (G.freq i) := by
  rw [shellPath,toGrid_coeff,shell_on_grid]
  rfl

theorem shellPath_coeff (V : Weights P.Time) (i : ℤ) :
    Capped.coeff (shellPath P G K m hZ j) i =
      coeff (shellWave V (integers G) m hZ (amp P) j) (G.freq i) := by
  refine ContinuousMap.ext fun t => ?_
  rw [shellPath_eq,shell_on_grid]
  rfl


theorem shellPath_entry (i : ℤ) (t : P.Time) (y : domain ε) :
    value 0 (Capped.coeff (shellPath P G K m hZ j) i t) y =
      harmonic Z (P.r t) j (G.freq i) y := by
  rw [shellPath,toGrid_coeff]
  exact (Capped.ae_iff (G := G)).mp
    (coeff_shellWave P.W (integers G) m hZ (amp P) j) i t y

theorem shellPath_observe (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y (shellPath P G K m hZ j) =
      (P.r t:ℂ)^j * synth Z j x y := by
  rw [shellPath,toGrid_observe]
  exact sample_shellWave P.W (integers G) m hZ (amp P) j t x y

theorem shellPath_signs (he : TableSigns σ Z) : Signs σ (shellPath P G K m hZ j) :=
  signs_of_coeff _ (shellPath_coeff P G K m hZ j P.W)
    (hermitian_shellWave P.W (integers G) m hZ (amp P) (he.1 j))
    (reflected_shellWave P.W (integers G) m hZ (amp P) (he.2 j))

theorem shellPath_lower (hn : n ≤ m) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (i : ℤ) (t : P.Time) :
    derivativeCLM (domain ε) m (by omega : 0+n ≤ m)
      (Capped.coeff (shellPath P G K m hZ j) i t) =
        Capped.coeff (shellPath P G K n hZ j) i t := by
  obtain ⟨ha,hb⟩ := domain_geometry h₀ hε
  apply coord_zero_injective _ n ha hb
  refine ContinuousMap.ext fun y => ?_
  rw [coord_derivativeCLM]
  change coord (domain ε) m 0 (Capped.coeff (shellPath P G K m hZ j) i t) y = _
  rw [← value_inside _ y.property,← value_inside _ y.property,shellPath_entry,shellPath_entry]

theorem seriesPath_eq (p : ℕ) :
    seriesPath P G K m hZ p = ∑ j ∈ Finset.Icc 1 p, shellPath P G K m hZ j := by
  rw [seriesPath,lattice,wave,map_sum]
  rfl

theorem tailPath_eq {p : ℕ} (hp : 1 ≤ p) :
    tailPath P G K m hZ p = ∑ j ∈ Finset.Icc 2 p, shellPath P G K m hZ j := by
  rw [tailPath,rest,lattice,lattice,← map_sub,wave_tail_eq _ _ _ _ _ hp,map_sum]
  rfl

end Allowance
end GsqgSingular.Carrier.Lift
