/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPeriodPotential
public import GsqgSingular.GraphLevelSynthesis
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Scaling the period cell

Write physical variables as x = δ z. The scalar and kernel acquire the
same amplitude a, typically δ^α. The stream then has the factor δ²
from the area element. This fixes the coefficient in the transport law.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Real Pointwise

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {α L δ a : ℝ} {G w : Field} {K : ℝ → ℝ → ℝ}

/-- Physical scalar at length scale δ with amplitude a. -/
def physical (a δ : ℝ) (w : Field) (x : Point) := a * w (δ⁻¹ • x)

/-- The Green kernel in coordinates of period L = 2π/δ. -/
def scaledKernel (a δ : ℝ) (G : Field) (r v : ℝ) := a * G (δ • (r,v))

theorem TorusKernel.scaled_locally (hG : TorusKernel α G) (a : ℝ) (hδ : 0 < δ) :
    LocallyIntegrable (Function.uncurry (scaledKernel a δ G)) volume := by
  suffices h : LocallyIntegrable (fun q : Point => G (δ • q)) volume from h.smul a
  refine locallyIntegrable_iff.mpr fun s hs => ?_
  have hc : IsCompact (δ • s) := hs.image (continuous_id.const_smul δ)
  have hi := ((hG.locally.integrableOn_isCompact hc).integrable_indicator
    hc.measurableSet).comp_smul hδ.ne'
  rw [← integrable_indicator_iff hs.measurableSet]
  refine hi.congr (Eventually.of_forall fun q => ?_)
  dsimp only
  have he : δ • q ∈ δ • s ↔ q ∈ s := smul_mem_smul_set_iff₀ hδ.ne' s q
  by_cases hq : q ∈ s
  · rw [indicator_of_mem (he.mpr hq),indicator_of_mem hq]
  · rw [indicator_of_notMem (mt he.mp hq),indicator_of_notMem hq]

theorem TorusKernel.scaled_strip (hG : TorusKernel α G) (L a : ℝ) (hδ : 0 < δ) :
    StripKernel (onPeriod L (scaledKernel a δ G)) := by
  refine onPeriod_of_locallyIntegrable L ?_ (hG.scaled_locally a hδ)
  exact measurable_const.mul (hG.measurable.comp (measurable_id.const_smul δ))

theorem TorusKernel.scaled_vertical (hG : TorusKernel α G) (a : ℝ) (hs : δ * L = 2*π)
    (r : ℝ) : Function.Periodic (scaledKernel a δ G r) L := by
  intro v
  have he : δ • (r,v+L) = δ • (r,v) + lattice (0,1) := by
    ext <;> simp [lattice,mul_add,hs]
  rw [scaledKernel,scaledKernel,he,hG.periodic]

theorem scalar_periodic {E : Type*} {f : Point → E} (hδ : 0 < δ) (hs : δ * L = 2*π)
    (hx : ∀ y, Function.Periodic (fun x => f (x,y)) L)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) L) :
    Periodic (fun x => f (δ⁻¹ • x)) := by
  intro x k
  have he : δ⁻¹ • (x + lattice k) =
      ((δ⁻¹ • x).1 + k.1 • L, (δ⁻¹ • x).2 + k.2 • L) := by
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      smul_eq_mul,lattice,zsmul_eq_mul,← hs] <;> field_simp
  dsimp only
  rw [he]
  exact ((hx ((δ⁻¹ • x).2 + k.2 • L)).zsmul k.1 (δ⁻¹ • x).1).trans
    ((hy (δ⁻¹ • x).1).zsmul k.2 (δ⁻¹ • x).2)

theorem physical_periodic (a : ℝ) (hδ : 0 < δ) (hs : δ * L = 2*π)
    (hx : ∀ y, Function.Periodic (fun x => w (x,y)) L)
    (hy : ∀ x, Function.Periodic (fun y => w (x,y)) L) :
    Periodic (physical a δ w) :=
  fun x k => congrArg (a * ·) (scalar_periodic hδ hs hx hy x k)

/-- Conversion from vertical source coordinates to vertical displacements. -/
theorem integral_flip (hL : 0 < L) {f : ℝ → ℝ} (hp : Function.Periodic f L) (Y : ℝ) :
    (∫ v in periodInterval L, f (Y-v)) = ∫ v in periodInterval L, f v := by
  have ht : -(L/2) ≤ L/2 := by linarith
  unfold periodInterval
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]
  have h := hp.intervalIntegral_add_eq (Y-L/2) (-(L/2))
  rw [show Y-L/2 + L = Y - -(L/2) by ring, show -(L/2) + L = L/2 by ring] at h
  exact h

/-- Full two-dimensional displacement representation on a period cell. -/
theorem cell_displacement (hL : 0 < L) (hK : ∀ r, Function.Periodic (K r) L)
    (hw : ∀ x, Function.Periodic (fun y => w (x,y)) L) (z : Point)
    (hi : IntegrableOn (cellIntegrand K w z) (periodCell L))
    (hj : IntegrableOn (fun q : Point => K q.1 q.2 * w (z-q)) (periodCell L)) :
    cellPotential L K w z = ∫ q in periodCell L, K q.1 q.2 * w (z-q) := by
  unfold cellPotential
  have hf (F : Field) (hF : IntegrableOn F (periodCell L)) :
      (∫ q in periodCell L, F q) =
        ∫ r in periodInterval L, ∫ v in periodInterval L, F (r,v) := by
    unfold periodCell
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod]
    rwa [Measure.prod_restrict,← Measure.volume_eq_prod]
  rw [hf _ hi,hf _ hj]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  let f (v : ℝ) := K r v * w (z.1-r,z.2-v)
  have hp : Function.Periodic f L := by
    intro v
    unfold f
    rw [hK r v, ← sub_sub]
    exact congrArg (K r v * ·) ((hw (z.1-r)).sub_eq (z.2-v))
  refine Eq.trans ?_ (integral_flip hL hp z.2)
  simp only [cellIntegrand,f, sub_sub_cancel]

theorem periodCell_scale (hδ : 0 < δ) (hs : δ * L = 2*π) :
    δ • periodCell L = cell := by
  have h (x : ℝ) : δ⁻¹ * x ∈ periodInterval L ↔ x ∈ Icc (-π) π := by
    rw [periodInterval,mem_Icc,mem_Icc,← abs_le,← abs_le,abs_mul,abs_inv,
      abs_of_pos hδ, inv_mul_le_iff₀ hδ]
    rw [← mul_div_assoc,hs]
    ring_nf
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hδ.ne',cell,Icc_prod_eq]
  exact and_congr (h z.1) (h z.2)

/-- The scaled stream pulls back to the physical potential, including
the area factor and the zero Fourier mode. -/
theorem TorusKernel.physical_potential (hG : TorusKernel α G)
    (hδ : 0 < δ) (hL : 0 < L) (hs : δ * L = 2*π)
    (hw : ∀ x, Function.Periodic (fun y => w (x,y)) L) (hc : Continuous w)
    (hf : SmoothPeriodic (physical a δ w)) (x : Point)
    (hi : IntegrableOn (cellIntegrand (scaledKernel a δ G) w (δ⁻¹ • x)) (periodCell L)) :
    Synthesis.potential α (physical a δ w) x =
      δ^2 * cellPotential L (scaledKernel a δ G) w (δ⁻¹ • x) := by
  let F : Field := fun q => G q * physical a δ w (x-q)
  have he (q : Point) : F (δ • q) =
      scaledKernel a δ G q.1 q.2 * w (δ⁻¹ • x - q) := by
    unfold F physical scaledKernel
    rw [smul_sub,inv_smul_smul₀ hδ.ne']
    ring
  have hm : IsCompact (periodCell L) := isCompact_Icc.prod isCompact_Icc
  have hj : IntegrableOn (fun q : Point => scaledKernel a δ G q.1 q.2 * w (δ⁻¹ • x - q))
      (periodCell L) :=
    ((hG.scaled_locally a hδ).integrableOn_isCompact hm).mul_continuousOn
      (hc.comp (continuous_const.sub continuous_id)).continuousOn hm
  have hd := Measure.setIntegral_comp_smul_of_pos volume F (periodCell L) hδ
  have hr : Module.finrank ℝ Point = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  simp_rw [he,periodCell_scale hδ hs,hr,smul_eq_mul] at hd
  rw [← hG.synthesize hf,cell_displacement hL (hG.scaled_vertical a hs) hw _ hi hj,hd,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hδ.ne'),one_mul]

end GsqgSingular.GraphLevel
