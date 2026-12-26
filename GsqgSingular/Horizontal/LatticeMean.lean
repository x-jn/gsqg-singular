/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeInverse
public import GsqgSingular.Horizontal.LatticePhysical
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Deleting only the final horizontal mean

The projection on nonzero modes removes the spatial average over one
period. This identity applies to the actual difference of the periodic
and planar Green potentials on both components of the bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ} {ε : ℝ}

theorem synth_continuous (u : Space G K W E m) :
    Continuous (fun p : ℝ × T => synth G K W E m p.1 p.2 u) := by
  have he : (fun p : ℝ × T => synth G K W E m p.1 p.2 u) =
      (fun p : ℝ × T => ∑' j, wave u p.1 p.2 j) :=
    funext fun p => (synth_hasSum u p.1 p.2).tsum_eq.symm
  rw [he]
  refine continuous_tsum (f := fun j (p : ℝ × T) => wave u p.1 p.2 j)
    (fun j => ?_) ((hasSum_weight u).summable.mul_left ‖W.w‖) ?_
  · unfold wave phase
    exact (by fun_prop : Continuous (fun p : ℝ × T =>
      Complex.exp (↑(G.freq j * p.1) * Complex.I))).smul
      ((coeff u j).continuous.comp continuous_snd)
  · intro j p
    exact (wave_le u p.1 p.2 j).trans (mul_le_mul_of_nonneg_right
      ((Real.le_norm_self _).trans (W.w.norm_coe_le_norm p.2)) (weight_nonneg _ _ _ _))

theorem synth_integrable (u : Space G K W E m) (t : T) :
    IntegrableOn (fun x => synth G K W E m x t u) G.cell := by
  have hc : Continuous (fun x => synth G K W E m x t u) :=
    (synth_continuous u).comp (continuous_id.prodMk continuous_const)
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

def removeMean (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  (project G K W {j | j ≠ 0}).map E m

theorem removeMean_contract (u : Space G K W E m) :
    ‖removeMean G K W E m u‖ ≤ ‖u‖ := project_contract _ _

theorem removeMean_eq (u : Space G K W E m) :
    removeMean G K W E m u = u - place G K W 0 (coeff u 0) := by
  refine Capped.ext fun j => ?_
  rw [removeMean, project_coeff, coeff_sub, coeff_place]
  by_cases h : j = 0
  · subst j; simp
  · simp [h]

@[simp] theorem removeMean_zero (u : Space G K W E m) :
    coeff (removeMean G K W E m u) 0 = 0 := by
  rw [removeMean_eq, coeff_sub, coeff_place]
  simp

theorem synth_removeMean (u : Space G K W E m) (x : ℝ) (t : T) :
    synth G K W E m x t (removeMean G K W E m u) =
      synth G K W E m x t u - (G.period : ℂ)⁻¹ • ∫ r in G.cell, synth G K W E m r t u := by
  rw [removeMean_eq, map_sub, synth_place, inversion u t 0]
  simp [phase]

def fluctuation (G : Grid) (f : ℝ → ℝ) (x : ℝ) := f x - G.period⁻¹ * ∫ r in G.cell, f r

theorem observe_removeMean (u : Space G K W (domain ε) m) (t : T) (y : domain ε)
    {f : ℝ → ℝ} (hf : ∀ x, observe G K W m t x y u = (f x : ℂ)) (x : ℝ) :
    observe G K W m t x y (removeMean G K W (domain ε) m u) = ↑(fluctuation G f x) := by
  let L := coordCLM (domain ε) m 0 y
  have he (x : ℝ) : L (synth G K W (domain ε) m x t u) = ↑(f x) := hf x
  change L (synth G K W (domain ε) m x t (removeMean G K W (domain ε) m u)) = _
  rw [synth_removeMean, map_sub, map_smul, ← L.integral_comp_comm (synth_integrable u t)]
  simp only [he, integral_complex_ofReal, fluctuation, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]

open GraphLevel
variable [FirstCountableTopology T]

/-- The discarded part is the mean of the physical potential difference,
computed over one horizontal period at the specified height and time. -/
theorem correction_fluctuation (D : ErrorMode.Family ε m) {q : ℝ → ℝ}
    (hq : D.q = fun y => (q y : ℂ)) (hw : ∀ t, W.w t ≤ 1)
    {u v : Space G K W (domain ε) m} (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32)
    {t : T} {f g : Field} (hf : Measurable f) (hg : Measurable g)
    (hfu : Represents u t f) (hgv : Represents v t g) (y : domain ε) :
    let P := (correction G W D hw).series K
    let z := removeMean G K W (domain ε) m (P.sum u - P.sum v)
    let d := fun x => ErrorMode.errorPotential D.α D.L D.δ (W.ω t) q f (x,y) -
      ErrorMode.errorPotential D.α D.L D.δ (W.ω t) q g (x,y)
    (∀ x, observe G K W m t x y z = ↑(fluctuation G d x)) ∧
    ‖z‖ ≤ ErrorMode.Family.lipschitzCost m D.α D.Q (1/32) * D.L^(1-D.α) * ‖u-v‖ := by
  have h := correction_difference D hq hw hu hv
  exact ⟨observe_removeMean _ t y (fun x => h.1 t f g hf hg hfu hgv (x,y) y.property),
    h.2 {j | j ≠ 0}⟩

end GsqgSingular.Horizontal.Capped
