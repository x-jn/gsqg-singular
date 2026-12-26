/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphFourier
public import GsqgSingular.SlowGraphClassical
public import GsqgSingular.SlowGraphOrder

@[expose] public section

/-!
# Selecting the slow graph by its classical equation

The selection criterion contains only the ball, reality and oddness,
initial data and the physical equation. Admissibility and each of the
Fourier conclusions are consequences of that criterion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphLevel (GraphEquation Admissible signedDensity bracket slice)

variable {T ε r R a B b : ℝ} {C : Clock T} {G : Grid} {m p : ℕ}
    {κ : ℝ → ℝ → ℝ} {φ lam : ℝ → ℝ} {Ψ : Time T → Field} {β ν : Scalar T}
    {D : KernelData ε m} {V : Rows C G ε m} {u : C.Paths G (domain ε) m}

structure Selected (κ : ℝ → ℝ → ℝ) (φ lam : ℝ → ℝ) (ν β : Scalar T)
    (Ψ : Time T → Field) (r : ℝ) (u : C.Paths G (domain ε) m) : Prop where
  small : ‖u‖ ≤ r
  parity : RealOdd u
  initial : ∀ x y, graphPath u ((0,x),y) = 0
  equation : ∀ t : Time T, GraphEquation (Icc 0 T) ε κ (signedDensity φ) lam
    (graphPath u) t (ν t) (β t) (Ψ t)

structure Conclusion (κ : ℝ → ℝ → ℝ) (φ lam : ℝ → ℝ) (ν β : Scalar T)
    (Ψ : Time T → Field) (r R b : ℝ) (u : C.Paths G (domain ε) m) : Prop
    extends Selected κ φ lam ν β Ψ r u where
  admissible : Admissible ε (Icc 0 T) (signedDensity φ) (graphPath u)
  differentiable : ∀ (t : Time T) x (y : domain ε), DifferentiableAt ℝ
    (bracket κ (signedDensity φ) (lam t) (ν t) (β t) (slice (graphPath u) t) (Ψ t) y) x
  odd : ∀ t : Time T, Function.Odd (slice (graphPath u) t)
  periodic : ∀ t y, Function.Periodic (fun x => graphPath u ((t,x),y)) G.period
  mean : coeff u 0 = 0
  fourier : ∀ t : Time T, ∀ j (y : domain ε),
    coord (domain ε) m 0 (coeff u j t) y = hat G (graphPath u) t j y
  summable : Summable (fun j => C.realMoment R b (G.freq j) (coeff u j))
  moment : (∑' j : ℤ, ⨆ t : Time T, Real.exp (R * |G.freq j|) *
    P (lam t) (G.freq j) ^ b * ‖coeff u j t‖) ≤ r

namespace Budget
variable (h : Budget D (complexify ν) V r a B)
    (hk : Kernel D κ (signedDensity φ)) (hm : V.Models β Ψ)
    (hl : ∀ t : Time T, lam t = C.scale t)
include h hk hm hl

theorem selected : Selected κ φ lam ν β Ψ r h.solution :=
  ⟨h.solves.small,h.realOdd hk hm,h.initial,fun t => h.equation hk hm t (hl t)⟩

theorem selected_unique (hu : Selected κ φ lam ν β Ψ r u) : u = h.solution := by
  refine h.unique_physical hk hm hu.small hu.parity hu.initial fun t => ?_
  have he := hu.equation t
  unfold GraphEquation at he ⊢
  rw [fullScale_val,← hl t]
  exact he

theorem conclusion (hφ : Band.Bump ε φ) (hr : r ≤ 1/32)
    (hf : coeff V.force 0 = 0) (hR : C.Reserve R p) (hb : b ≤ p) :
    Conclusion κ φ lam ν β Ψ r R b h.solution := by
  have ho := h.realOdd hk hm
  have he := realMoment_bound hR hb h.solution
  refine ⟨h.selected hk hm hl,h.solves.admissible hφ D.small D.upper D.order hr,?_,?_,
    graph_periodic _,h.solves.mean_zero hf,ho.fourier,he.1,?_⟩
  · intro t x y
    rw [slice_eq,hl]
    exact h.bracket_differentiable hk hm t x y
  · intro t
    rw [slice_eq]
    exact ho.plane_odd t
  · simp_rw [hl]
    exact he.2.trans h.solves.small

end Budget
end GsqgSingular.SlowGraph.Clock
