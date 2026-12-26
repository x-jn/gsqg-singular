/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticePhysical
public import GsqgSingular.Horizontal.LatticeReal

@[expose] public section

/-!
# Physical interpretation of a capped graph series

Only the values on the bands enter the potentials. The field and the
graph slice use the same zero extension off them.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε : ℝ} {m : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {u : Space G K W (domain ε) m} {κ : ℝ → ℝ → ℝ} {q : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

theorem slice_eq (ha : a ≤ 0) (u : Space G K W (domain ε) m) (s : Window a) :
    slice (graph ha u) s = Capped.field u s := by
  funext z
  rw [slice,graph_eq,Capped.field,KernelData.graph,Weights.synth_atTime,synth_plain]

theorem represents (ha : a ≤ 0) (hr : Capped.Hermitian u) (s : Window a) :
    Capped.Represents u s (slice (graph ha u) s) := by
  rw [slice_eq]
  exact hr.represents s

theorem graph_observe (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (s : Window a) (x : ℝ) (y : domain ε) :
    graph ha u ((s,x),y) = (observe G K W m s x y u).re := by
  rw [graph_eq,value_at]
  rfl

theorem graph_series (ha : a ≤ 0) (D : KernelData ε m)
    (hq : D.q = fun y => (q y : ℂ)) (hκ : GraphKernel.Agrees κ D.α D.c D.χ)
    (hw : ∀ s, W.w s ≤ 1) (hu : ‖u‖ ≤ 1/32) (hr : Capped.Hermitian u)
    (s : Window a) (x : ℝ) (y : domain ε) :
    graph ha (((Capped.graph G W D hw).series K).sum u) ((s,x),y) =
      graphPotential κ (W.ω s) q (slice (graph ha u) s) (x,y) -
      graphPotential κ (W.ω s) q 0 (x,y) := by
  have hf : Measurable (slice (graph ha u) s) := by
    rw [slice_eq]
    exact field_measurable _ _
  have he := Capped.graph_physical D hq hκ hw hu hf (represents ha hr s) (x,y) y.property
  rw [graph_observe]
  exact (congrArg Complex.re he).trans (Complex.ofReal_re _)

theorem periodic_series (ha : a ≤ 0)
    {α L δ C : ℝ} {P H : Space G K W (domain ε) m → Space G K W (domain ε) m}
    (h : PeriodicPair α L δ q C P H) (hu : ‖u‖ ≤ 1/32) (hr : Capped.Hermitian u)
    (s : Window a) (x : ℝ) (y : domain ε) :
    let κ := onPeriod L (periodicKernel α δ)
    graph ha (H u) ((s,x),y) =
      graphPotential κ (W.ω s) q (slice (graph ha u) s) (x,y) -
      graphPotential κ (W.ω s) q 0 (x,y) := by
  intro κ
  have he := (h.physical u hu hr s (x,y) y.property).2
  rw [graph_observe,slice_eq]
  exact (congrArg Complex.re he).trans (Complex.ofReal_re _)

end GsqgSingular.GraphLevel.Lattice
