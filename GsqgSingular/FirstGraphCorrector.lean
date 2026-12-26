/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSelect
public import GsqgSingular.FirstGraphTerms
public import GsqgSingular.FirstGraphTrace

@[expose] public section

/-!
# The selected nonlinear correction

These implications use numerical bounds at a single real scale.
The tangent bound and the estimates for the selected linear mode solver
are named explicitly. The complete lattice solution has all the symmetries
of the first strip and depends continuously on the parameter.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
open Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {M : ℕ} {ε : ℝ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C K r b d e₀ : ℝ} {q : ℝ → ℝ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    (ι : Jet (domain ε) M →L[ℝ] H)
    (hc : 0 ≤ C) (hι : Dominated ι C)

theorem inside {w z : p.Layer G ε M} (hb : 0 ≤ b)
    (hw : ‖w‖ + 2 * (p.lowerCost M * b) ≤ r) (hz : ‖z‖ ≤ p.lowerCost M * b) :
    ‖w‖ ≤ r ∧ ‖w+z‖ ≤ r := by
  have h₀ := mul_nonneg (p.lowerCost_pos M).le hb
  exact ⟨by linarith only [hw,h₀],(norm_add_le _ _).trans (by linarith only [hw,h₀,hz])⟩

variable {X : Type*} [TopologicalSpace X]

include hc hι in
theorem corrector
    (hM : (M:ℝ)+1 ≤ p.L) (hT : p.T ≤ p.L^41) (hK : 0 ≤ K)
    {F : p.Modes (domain ε) M} (hf : p.Estimates ι K F)
    (hd : ∀ k f g, F k (f-g) = F k f - F k g)
    (hbar : ∀ k g, F (-k) (barPath g) = barPath (F k g))
    (ho : ∀ k (g : C(p.I,Jet (domain ε) M)), (∀ t, ∀ y ∈ domain ε,
      value 0 (g t) (-y) = conj (value 0 (g t) y)) →
      ∀ t, ∀ y ∈ domain ε, value 0 (F k g t) (-y) = -conj (value 0 (F k g t) y))
    (hf₀ : ∀ g, F 0 g = 0)
    (hq : D.q = fun y => (q y : ℂ)) (hodd : Function.Odd q) (hχ : Function.Even D.χ)
    (hr : 8*r < 1) (hb : 0 ≤ b)
    (w e : p.Layer G ε M) (g : X → p.Layer G ε M → p.Layer G ε M)
    (hw : ‖w‖ + 2 * (p.lowerCost M * b) ≤ r)
    (how : w ∈ p.symmetric (-1) G ε M) (hee : e ∈ p.symmetric 1 G ε M)
    (ht : ∀ u, p.bill ι (p.tangent R w u) ≤ d * p.mass ι u)
    (he₀ : 0 ≤ e₀)
    (hg : ∀ x u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g x u - g x v‖ ≤ e₀ * ‖u-v‖)
    (heg : ∀ x u, ‖u‖ ≤ r → u ∈ p.symmetric (-1) G ε M → g x u ∈ p.symmetric 1 G ε M)
    (hcg : ∀ u, ‖u‖ ≤ r → Continuous fun x => g x u)
    (hsmall : ∀ x, cost M K 1 * (p.sourceCost M C *
      (‖g x w‖ + (periodicCost D r * ‖w‖ + ‖e‖))) ≤ b/4)
    (hstep : cost M K 1 * (d + p.remainderCost D C r b e₀) ≤ 1/4) :
    ∃ z : X → p.Layer G ε M, Continuous z ∧
      ∀ x, p.mass ι (z x) ≤ b ∧ ‖z x‖ ≤ p.lowerCost M * b ∧
        z x ∈ p.symmetric (-1) G ε M ∧ p.mode (z x) 0 = 0 ∧
        ∀ i, p.mode (z x) i = F (G.freq i) (p.mode (p.source R w e (g x) (z x)) i) := by
  obtain ⟨A,hA,hsub,hbound,hcont⟩ := p.lift ι hc hι hM hT hK hf hd G
  let S := p.symmetric (-1) G ε M
  let B (x : X) (u : p.Layer G ε M) := A (p.source R w e (g x) u)
  have inside' {u : p.Layer G ε M} (h : p.mass ι u ≤ b) :=
    p.inside hb hw (p.ordinary_le ι hc hι h)
  have sel (x : X) : Selection (p.gauge ι hc hι G) S b (B x) := by
    refine p.select R ι hc hι hr hb w e (g x) A hw ht he₀ (hg x)
      hsub hbound (hsmall x) hstep p.symmetric_closed p.symmetric_zero ?_
    intro z hz h
    obtain ⟨h₁,h₂⟩ := inside' h
    refine p.solver_symmetry D.small D.upper hbar ho (hA _) ?_
    exact p.source_even R hq hodd hχ how hz (heg x _ h₂ (p.symmetric_add how hz)) hee
      (by linarith only [hr,h₁]) (by linarith only [hr,h₂])
  refine ⟨fun x => (sel x).solution,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    refine (sel x).tendsto_solution sel ?_
    intro u _ hu
    exact (hcont.comp (p.source_continuous R w e u (hcg _ (inside' hu).2))).tendsto x
  · intro x
    let z := (sel x).solution
    have hf' (i : ℤ) :
        p.mode (z) i = F (G.freq i) (p.mode (p.source R w e (g x) z) i) :=
      (congrArg (fun u => p.mode u i) (sel x).fixed.symm).trans (hA _ _)
    refine ⟨(sel x).bound,p.ordinary_le ι hc hι (sel x).bound,(sel x).mem,?_,hf'⟩
    exact (hf' 0).trans (by rw [G.freq_zero,hf₀])

end GsqgSingular.FirstGraph.Scale
