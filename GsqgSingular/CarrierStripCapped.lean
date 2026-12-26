/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLattice
public import GsqgSingular.CarrierExpansion
public import GsqgSingular.CarrierStripResponse
public import GsqgSingular.Horizontal.LatticeLinear
public import GsqgSingular.Horizontal.LatticeInverse

@[expose] public section

/-!
# Agreement with the capped analytic operator

The identity uses Fourier inversion at every cap. The Taylor sum,
its linearization and its nonlinear part are all evaluated on the same
coefficients before and after changing the cap.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {α ε ω μ : ℝ} {m p : ℕ} {G : Capped.Grid} {K : ℝ≥0∞} {W : Weights T}
    {D : KernelData ε m} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}

section
variable (K : ℝ≥0∞) (A : D.Response W G.measure) (hw : ∀ t, W.w t ≤ 1)
    (u : Strip W G.measure ε m)

theorem toGrid_linear :
    fderiv ℂ ((Capped.graph G W D hw).series K).sum 0 (toGrid G K W ε m u) =
      toGrid G K W ε m (A.L u) := by
  obtain ⟨hp,hd⟩ := domain_geometry D.small D.upper
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  apply coord_zero_injective (domain ε) m hp hd
  apply ContinuousMap.ext
  intro y
  rw [Capped.graph_linear_mode D hw,toGrid_coeff,toGrid_coeff]
  exact ((Capped.ae_iff (G := G)).mp (A.mode u) i t y).symm

variable {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {κ : ℝ → ℝ → ℝ} (hκ : GraphKernel.Agrees κ D.α D.c D.χ)
    (hu : ‖u‖ ≤ 1/32) (g : T → Field)
    (hg : ∀ t, Measurable (g t))
    (hrep : ∀ t, GraphKernel.Represents G.measure (atTime u t) (g t))

include hq hκ hu hg hrep

theorem toGrid_apply_eq :
    ((Capped.graph G W D hw).series K).sum (toGrid G K W ε m u) =
      toGrid G K W ε m (A.apply u) := by
  obtain ⟨hp,hd⟩ := domain_geometry D.small D.upper
  apply Capped.ext_synth
  intro x t
  apply coord_zero_injective (domain ε) m hp hd
  apply ContinuousMap.ext
  intro y
  have h : Capped.Represents (toGrid G K W ε m u) t (g t) := by
    intro z hz
    rw [toGrid_synth,← synth_atTime]
    exact hrep t z hz
  have hb := Capped.graph_physical D hq hκ hw ((toGrid_norm u).trans hu)
    (hg t) h (x,y) y.property
  rw [toGrid_synth]
  exact hb.trans (A.identity hq hκ (hw t) hu (hg t) (hrep t) (x,y) y.property).symm


theorem toGrid_nonlinear :
    ((Capped.graph G W D hw).nonlinear K).sum (toGrid G K W ε m u) =
      toGrid G K W ε m (A.p.sum u) := by
  have hs : 8 * ‖toGrid G K W ε m u‖ < 1 := by linarith [toGrid_norm (K := K) u]
  have he := (Capped.graph G W D hw).taylor hs
  rw [toGrid_apply_eq K A hw u hq hκ hu g hg hrep,
    toGrid_linear K A hw u, KernelData.Response.apply, map_add] at he
  exact (add_left_cancel he).symm

end

section
variable (K : ℝ≥0∞) (A : D.Response W G.measure) (hw : ∀ t, W.w t ≤ 1)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hα : D.α = α) (hc : D.c = GraphKernel.greenConstant α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hω : ∀ t, W.ω t = ω) (r : C(T, ℝ))

include A hα hc hχ hq hω

theorem capped_frozen :
    fderiv ℂ ((Capped.graph G W D hw).series K).sum 0 (rest G K W m s.regular r p) =
      rest G K W m (s.line_regular H) r p := by
  have he := toGrid_linear K A hw (tail W (integers G) m s.regular r p)
  rw [frozen_tail (integers G) A s H hα hc hχ hq hω r,tail,tail,
    map_sub (toGrid G K W ε m),map_sub (toGrid G K W ε m)] at he
  exact he

theorem capped_nonlinear (res : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (hu : ‖wave W (integers G) m s.regular r p‖ ≤ 1/32) :
    ((Capped.graph G W D hw).nonlinear K).sum (lattice G K W m s.regular r p) =
      lattice G K W m (s.potential H) r p + toGrid G K W ε m (defect (integers G) A s H r) := by
  have hK : GraphKernel.Agrees (GraphKernel.potential α (GraphKernel.greenConstant α))
      D.α D.c D.χ := by
    rw [hα,hc,hχ]
    exact GraphKernel.agrees_full _ _
  have ht := toGrid_nonlinear K A hw (wave W (integers G) m s.regular r p)
    hq hK hu (fun t => displacement p Z (r t)) (fun t => displacement_measurable s.regular p (r t))
    (represents_wave W (integers G) m r s H res hf)
  rw [lattice,lattice,ht,← map_add,← nonlinear_tail (integers G) A s H hα hc hχ hq hω r,
    sub_add_cancel]

end
end GsqgSingular.Carrier.Lift
