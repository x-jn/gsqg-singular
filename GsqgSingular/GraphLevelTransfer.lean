/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelSolution
public import GsqgSingular.GraphLevelDifference
public import GsqgSingular.RieszPeriodic
public import GsqgSingular.FlowReflection
public import GsqgSingular.Conservation

@[expose] public section

/-!
# Transfer of the periodic graph equation to the original gSQG equation

The kernel is the mean-zero periodization of the planar Riesz potential.
The dynamical input is a smooth solution of the graph equation.
All conclusions are on the prescribed closed interval.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Real

variable {α L δ e S l t : ℝ} {φ p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

theorem torus_kernel (ha : 1 < α) (hb : α < 2) :
    TorusKernel α (Riesz.periodicGreen α) :=
  ⟨Riesz.periodicGreen_measurable ha hb,Riesz.periodicGreen_integrable ha hb,
    Riesz.periodicGreen_periodic ha hb,Riesz.periodicGreen_symbol ha hb⟩

/-- Gᵖᵉʳ(z) = δ^α G_{𝕋²}(δ z), with the area normalization. -/
def periodicKernel (α δ : ℝ) := scaledKernel (δ^α) δ (Riesz.periodicGreen α)

/-- Exact restriction after periodization and scaling. -/
theorem Admissible.torus_graph (A : Admissible e I (signedDensity φ) Z)
    (ha : 1 < α) (hb : α < 2) (h : Band.Bump e φ)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hL : 0 < L) (hw : 5/2 < L) (hδ : 0 < δ) (hs : δ * L = 2*π)
    (ht : t ∈ I)
    (hf : SmoothPeriodic (torusPath hL (δ^α) δ (signedDensity φ) lam Z t))
    (X : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    let θ := torusPath hL (δ^α) δ (signedDensity φ) lam Z t
    let z : Point := (X,y + Z ((t,lam t*X),y))
    θ (δ • z) = δ^α * Band.b φ y ∧
      Synthesis.potential α θ (δ • z) = δ^2 *
        graphPotential (onPeriod L (periodicKernel α δ)) (lam t) (signedDensity φ)
          (slice Z t) (lam t * X,y) := by
  intro θ z
  have hn := normalized h A.narrow
  have h0 (q : Point) : 5/4 ≤ |q.2| → scalarPath (signedDensity φ) lam Z t q = 0 :=
    (A.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  constructor
  · have hz : |z.2| < L - 5/4 :=
      (A.height_bound hi ht hy (lam t*X)).2.trans (by linarith)
    unfold θ torusPath physical
    rw [inv_smul_smul₀ hδ.ne',periodize_chart hL hw h0 hz]
    exact congrArg (δ^α * ·) (W_eq_b (lam := lam) h A hi ht hy X)
  · have hc := (periodize_smooth hL hw h0 (slice_smooth (A.W_C1 hi hl) ht)).continuous
    have hK := (torus_kernel ha hb).scaled_strip L (δ^α) hδ
    have hcell := A.cell_restriction hi hl hn hK hL hw ht X hy
    have hi' : IntegrableOn (cellIntegrand (periodicKernel α δ)
        (periodize hL (scalarPath (signedDensity φ) lam Z t)) (δ⁻¹ • δ • z)) (periodCell L) := by
      rw [inv_smul_smul₀ hδ.ne']
      exact hcell.1
    have hpot := (torus_kernel ha hb).physical_potential hδ hL hs (periodize_vertical hL _)
      hc hf (δ • z) hi'
    rw [inv_smul_smul₀ hδ.ne'] at hpot
    exact hpot.trans (congrArg (δ^2 * ·) hcell.2)

theorem Admissible.torus_even (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hn : Normalized e p) (ht : t ∈ I) (hL : 0 < L) (hw : 5/2 < L)
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) (a δ : ℝ) :
    Function.Even (torusPath hL a δ p lam Z t) := by
  have h0 (q : Point) : 5/4 ≤ |q.2| → scalarPath p lam Z t q = 0 :=
    (A.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  have he := periodize_even hL hw h0 (A.slice_even hi ht hz)
  intro x
  unfold torusPath physical
  rw [smul_neg,he _]

/-- Transfer of the unforced periodic graph to a smooth, centered solution.
This is the scalar reconstruction step of (nl:realwave). -/
theorem periodic_solution (ha : 1 < α) (hb : α < 2) (h : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hS : 0 < S)
    (hz : ContDiffOn ℝ ∞ Z (shape (Icc 0 S) (bands e)))
    (hsmall : ∀ q ∈ shape (Icc 0 S) (bands e), |Z q| +
      ‖fderivWithin ℝ Z (shape (Icc 0 S) (bands e)) q ((0,0),1)‖ ≤ 1/16)
    (hL : 0 < L) (hw : 5/2 < L) (hδ : 0 < δ) (hs : δ * L = 2*π) (hl : l ≠ 0)
    (hper : ∀ t ∈ Icc 0 S, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t,x),y)) (l*L))
    (heq : ∀ t ∈ Icc 0 S, GraphEquation (Icc 0 S) e (onPeriod L (periodicKernel α δ))
      (signedDensity φ) (fun _ => l) Z t 1 0 (fun _ => 0)) :
    let θ := torusPath hL (δ^α) δ (signedDensity φ) (fun _ => l) Z
    let u := fun t => Synthesis.velocity α (θ t)
    Solves α (θ 0) S θ u ∧
      Datum (GsqgSingular.center (θ 0)) ∧
      Solves α (GsqgSingular.center (θ 0)) S (fun t x => θ t x - mean (θ 0)) u ∧
      (∀ t ∈ Icc 0 S, mean (θ t) = mean (θ 0)) ∧
      (∀ t ∈ Icc 0 S, ∀ X, ∀ y ∈ bands e,
        θ t (δ • (X,y + Z ((t,l*X),y))) = δ^α * Band.b φ y) ∧
      ((∀ x, ∀ y ∈ bands e, Z ((0,-x),-y) = -Z ((0,x),y)) →
        ∀ t ∈ Icc 0 S, Function.Even (θ t) ∧ u t 0 = 0) := by
  intro θ u
  have A := admissible_of_bump h he he' (hz.of_le (by simp)) hsmall
  have hn := normalized h he'
  have hd : Solves α (θ 0) S θ u :=
    A.solves hb.le (torus_kernel ha hb) hS hn (signedDensity_smooth h)
      contDiffOn_const hz hL hw hδ hs hper (fun _ _ => ⟨hl,hasDerivWithinAt_const _ _ _⟩) heq
  have hc := centered_solution hd
  have hi := uniqueDiffOn_Icc hS
  refine ⟨hd,hc.1,hc.2,fun _ ht => hd.mean_eq ht,?_,?_⟩
  · intro r hr X y hy
    have hr' : UniformDecay.Regular S θ := ⟨hS,hd.smooth,hd.periodic⟩
    exact (A.torus_graph (lam := fun _ => l) ha hb h hi contDiffOn_const hL hw hδ hs
      hr (hr'.slice hr) X hy).1
  · intro hsym r hr
    have hf : Function.Even (θ 0) := A.torus_even hi hn (left_mem_Icc.mpr hS.le) hL hw
      hsym (δ^α) δ
    have hmir := FlowReflection.symmetry ha hb.le hd hf hr
    refine ⟨fun z => (hmir z).1,?_⟩
    have hu := (hmir 0).2
    rw [neg_zero] at hu
    have hu₁ := congrArg Prod.fst hu
    have hu₂ := congrArg Prod.snd hu
    rw [Prod.fst_neg] at hu₁
    rw [Prod.snd_neg] at hu₂
    exact Prod.ext (by change (u r 0).1 = 0; linarith) (by change (u r 0).2 = 0; linarith)

end GsqgSingular.GraphLevel
