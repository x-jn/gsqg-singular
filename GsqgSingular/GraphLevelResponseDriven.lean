/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseC1
public import GsqgSingular.GraphLevelResponseGenerator

@[expose] public section

/-!
# From a driven frequency trajectory to the exact graph equation

Exterior potentials need only have a representative after composition
with the graph, modulo functions independent of the horizontal variable.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip Hermitian)

variable {S ε : ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (Time.J S)}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

namespace Time

/-- Dynamics on the Fourier side, with a common exceptional set. -/
def Follows (h : 0 ≤ S) (u : Strip W μ ε m) (v : Strip W μ ε n) : Prop :=
  ∀ᵐ k ∂μ, Derivative h (coeff u k) (coeff v k)

theorem Follows.add {h : 0 ≤ S} {u u' : Strip W μ ε m} {v v' : Strip W μ ε n}
    (h₁ : Follows h u v) (h₂ : Follows h u' v') :
    Follows h (u+u') (v+v') := by
  filter_upwards [h₁,h₂,coeff_add u u',coeff_add v v'] with k ha hb hu hv
  rw [derivative_iff,hu,hv,Pi.add_apply,Pi.add_apply]
  intro t y
  rw [map_add,map_add,(derivative_iff _ _ _).mp ha t y,(derivative_iff _ _ _).mp hb t y]

theorem column_add (h : 0 ≤ S) (u v : Strip W μ ε m) (t : J S) (x : ℝ) (y : domain ε) :
    column h (u+v) 0 ((t,x),y) = column h u 0 ((t,x),y) + column h v 0 ((t,x),y) := by
  let L := (coordCLM (domain ε) m 0 y).comp (W.synthCLM μ (domain ε) m t x)
  rw [column_eq,column_eq,column_eq]
  exact congrArg Complex.re (map_add L u v)

theorem column_slice (h : 0 ≤ S) (u : Strip W μ ε m) (t : J S) :
    GraphLevel.slice (column h u 0) t = KernelData.graph u t := by
  funext z
  simp only [GraphLevel.slice,column,KernelData.graph,synth_atTime,projIcc_of_mem h t.property]

/-- Evaluation on the complete graph followed by removal of a constant
mode. No projection is applied to the graph in the argument of Ψ. -/
def Trace (h : 0 ≤ S) (u g : Strip W μ ε m) (Ψ : Path) : Prop :=
  ∀ (t : J S) (y : domain ε), ∃ c : ℝ, ∀ x : ℝ,
    Ψ t (x/W.ω t,y + column h u 0 ((t,x),y)) = column h g 0 ((t,x),y) + c

end Time

namespace Family.TorusResponse
open Time (column J Follows Trace scaledX)

variable {D : Family ε m} {φ lam : ℝ → ℝ} {Ψ : Path} (R : D.TorusResponse W μ)

def Driven (h : 0 ≤ S) (hn : n+1 ≤ m) (u g : Strip W μ ε m) : Prop :=
  Follows h u (scaledX hn (R.apply u + g))

variable [SigmaFinite μ] [μ.IsNegInvariant]

theorem bracket_trace (h : 0 ≤ S)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    {u g : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32) (hr : Hermitian u)
    (he : Trace h u g Ψ) (t : J S) (ht : W.w t ≤ 1) (y : domain ε) :
    let K := onPeriod D.L (periodicKernel D.α D.δ)
    let f := GraphLevel.slice (column h u 0) t
    ∃ c : ℝ, bracket K (signedDensity φ) (W.ω t) 1 0 f (Ψ t) y =
      fun x => column h (R.apply u + g) 0 ((t,x),y) + c := by
  intro K f
  obtain ⟨c,hc'⟩ := he t y
  have hmeas : Measurable f := by
    unfold f
    rw [Time.column_slice]
    exact KernelData.graph_measurable _ _
  let b := graphPotential K (W.ω t) (signedDensity φ) 0 (0,y)
  refine ⟨b+c,?_⟩
  funext x
  have hi : coord (domain ε) m 0 (synth μ (coeff (R.apply u)) x t) y =
      ((graphPotential K (W.ω t) (signedDensity φ) f (x,y) - b : ℝ) : ℂ) :=
    R.identity hq hc hχ ht hu hmeas (Time.column_represents h hr t) (x,y) y.property
  rw [Time.column_add,Time.column_eq,hi,Complex.ofReal_re]
  have hΨ : Ψ t (x/W.ω t,y + f (x,y)) = column h g 0 ((t,x),y) + c := hc' x
  simp only [bracket,one_mul,zero_div,zero_mul,sub_zero,hΨ]
  ring

/-- A lifted source inserted before the horizontal derivative gives the
pointwise graph equation with the corresponding exterior potential. -/
theorem driven_graph (hS : 0 < S) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hw : ∀ t, W.w t ≤ 1) (hω : ∀ t : J S, lam t = W.ω t)
    {hn : n+1 ≤ m} {u g : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32) (hr : Hermitian u)
    (he : Trace hS.le u g Ψ) (heq : R.Driven hS.le hn u g) :
    let Z := column hS.le u 0
    Admissible ε (J S) (signedDensity φ) Z ∧
      (∀ t : J S, GraphKernel.Represents μ (atTime u t) (GraphLevel.slice Z t)) ∧
      (∀ t ∈ J S, GraphEquation (J S) ε (onPeriod D.L (periodicKernel D.α D.δ))
        (signedDensity φ) lam Z t 1 0 (Ψ t)) := by
  intro Z
  let v := scaledX hn (R.apply u + g)
  have hz := Time.joint (u := u) (v := v) hS D.small D.upper D.order heq
  have hrep := Time.column_represents hS.le hr
  have hsmall := graph_small D.small D.upper D.order hz hw hu hrep
  refine ⟨admissible_of_bump hφ D.small D.upper hz hsmall,hrep,?_⟩
  intro r hr' x y hy
  let t : J S := ⟨r,hr'⟩
  let z : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  obtain ⟨c,hc'⟩ := R.bracket_trace hS.le hq hc hχ hu hr he t (hw t) z
  have hx := (Time.column_horizontal hS.le hn (R.apply u + g) t x z).add_const c
  have hd := Time.column_time (u := u) (v := v) (h := hS.le) heq t x z
  change HasDerivWithinAt (fun a => Z ((a,x),z))
    (lam t * deriv (bracket _ _ (lam t) 1 0 (GraphLevel.slice Z t) (Ψ t) z) x) (J S) t
  rw [hω t,hc',hx.deriv,Time.horizontal,projIcc_of_mem hS.le t.property,
    mul_div_cancel₀ _ (W.ω_pos t).ne']
  exact hd

end Family.TorusResponse
end GsqgSingular.GraphLevel.ErrorMode
