/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPhysical
public import GsqgSingular.Horizontal.LatticeEquiv
public import GsqgSingular.Horizontal.LatticeCoherence
public import GsqgSingular.Horizontal.LatticePhysical

@[expose] public section

/-!
# All caps from a single uncapped carrier

The cap changes only the norm. Every lattice coefficient and every spatial
observation agrees with the same finite polynomial at every cap.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {ε : ℝ} {m p : ℕ} {V W : Weights T} {G : Capped.Grid} {J K : ℝ≥0∞}
    {Z : Coeff}

theorem integers (G : Capped.Grid) : Integers G.measure := first G.N G.positive

def toGrid (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (ε : ℝ) (m : ℕ) :
    Strip W G.measure ε m →L[ℂ] Capped.Space G K W (domain ε) m :=
  (Capped.lower (show K ≤ ∞ from le_top)).comp
    (Capped.firstIso G W (domain ε) m).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem toGrid_apply (u : Strip W G.measure ε m) :
    toGrid G K W ε m u =
      Capped.lower le_top ((Capped.firstIso G W (domain ε) m).symm u) := rfl

theorem toGrid_norm (u : Strip W G.measure ε m) : ‖toGrid G K W ε m u‖ ≤ ‖u‖ := by
  rw [toGrid_apply]
  exact (Capped.lower_contract _ _).trans_eq ((Capped.firstIso G W (domain ε) m).symm.norm_map _)

theorem toGrid_coeff (u : Strip W G.measure ε m) (i : ℤ) :
    Capped.coeff (toGrid G K W ε m u) i = coeff u (G.freq i) := by
  rw [toGrid_apply,Capped.lower_coeff,Capped.firstIso_symm_coeff]

theorem toGrid_lower (hK : K ≤ J) (u : Strip W G.measure ε m) :
    Capped.lower hK (toGrid G J W ε m u) = toGrid G K W ε m u := by
  refine Capped.ext fun j => ?_
  rw [Capped.lower_coeff,toGrid_coeff,toGrid_coeff]

theorem toGrid_synth (u : Strip W G.measure ε m) (x : ℝ) (t : T) :
    Capped.synth G K W (domain ε) m x t (toGrid G K W ε m u) =
      StarProduct.synth G.measure (coeff u) x t := by
  let e := Capped.firstIso G W (domain ε) m
  have h := Capped.synth_firstIso (e.symm u) x t
  change StarProduct.synth G.measure (coeff (e (e.symm u))) x t = _ at h
  rw [e.apply_symm_apply] at h
  rw [h,← (Capped.synth_hasSum _ _ _).tsum_eq,← (Capped.synth_hasSum _ _ _).tsum_eq]
  apply tsum_congr
  intro i
  dsimp only [e]
  rw [Capped.wave,Capped.wave,toGrid_coeff,Capped.firstIso_symm_coeff]

theorem toGrid_observe (u : Strip W G.measure ε m) (t : T) (x : ℝ) (y : domain ε) :
    Capped.observe G K W m t x y (toGrid G K W ε m u) = sample W G.measure m t x y u := by
  rw [Capped.observe,ContinuousLinearMap.comp_apply,toGrid_synth]
  rfl


def lattice (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ) :=
  toGrid G K W ε m (wave W (integers G) m hZ r p)

def rest (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ) :=
  lattice G K W m hZ r p - lattice G K W m hZ r 1

theorem lattice_entry (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ)
    (i : ℤ) (t : T) (y : domain ε) :
    value 0 (Capped.coeff (lattice G K W m hZ r p) i t) y =
      profile Z (r t) p (G.freq i) y := by
  rw [lattice,toGrid_coeff]
  exact (Capped.ae_iff (G := G)).mp (coeff_wave W (integers G) m hZ r p) i t y

theorem rest_entry (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ)
    (i : ℤ) (t : T) (y : domain ε) :
    value 0 (Capped.coeff (rest G K W m hZ r p) i t) y =
      profile Z (r t) p (G.freq i) y - profile Z (r t) 1 (G.freq i) y := by
  rw [rest,Capped.coeff_sub,sub_apply,value_sub,Pi.sub_apply,lattice_entry,lattice_entry]

theorem lattice_observe (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ)
    (t : T) (x : ℝ) (y : domain ε) :
    Capped.observe G K W m t x y (lattice G K W m hZ r p) =
      polynomial p Z (r t) x y := by
  rw [lattice,toGrid_observe,sample_wave]

theorem rest_observe (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ)
    (t : T) (x : ℝ) (y : domain ε) :
    Capped.observe G K W m t x y (rest G K W m hZ r p) =
      polynomial p Z (r t) x y - polynomial 1 Z (r t) x y := by
  rw [rest,map_sub,lattice_observe,lattice_observe]

theorem rest_norm (G : Capped.Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ) :
    ‖rest G K W m hZ r p‖ ≤
      ‖wave W (integers G) m hZ r p - wave W (integers G) m hZ r 1‖ := by
  rw [rest,lattice,lattice,← map_sub]
  exact toGrid_norm _

end GsqgSingular.Carrier.Lift
