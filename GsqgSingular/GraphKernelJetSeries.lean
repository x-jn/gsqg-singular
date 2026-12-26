/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelAllOrders
public import GsqgSingular.GraphKernelSynthesis

@[expose] public section

/-!
# The actual graph difference as a convergent series of jets

The smallness test depends only on the first two vertical components.
The higher order need only be finite. The synthesized jet represents
all one-sided derivatives up to the endpoints of both closed intervals.
-/

noncomputable section
open MeasureTheory Filter Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct

variable {m : ℕ} {ε ω : ℝ} {μ : Measure ℝ}
  {u : ℝ → Jet (domain ε) m} {f : Field} {K : ℝ → ℝ → ℝ} {p : ℝ → ℝ}

theorem Data.unitWeight (hu : Data μ ω u) : Weighted μ (fun _ => 1) ω u :=
  ⟨measurable_const, fun _ => zero_le_one, hu.strong, by simpa using hu.finite⟩

theorem Data.firstJet_data (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) :
    Data μ ω (fun k => firstJet hm (u k)) := by
  have hh := hu.unitWeight.first hω hm
  exact ⟨hh.strong, by simpa using hh.finite⟩

set_option maxHeartbeats 500000 in
theorem Represents.firstJet_rep (hrep : Represents μ u f)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) :
    Represents μ (fun k => firstJet hm (u k)) f := by
  intro x hx
  have hs : synth μ (fun k => firstJet hm (u k)) x.1 = firstJet hm (synth μ u x.1) :=
    synth_map (E := Jet (domain ε) m) (F := Jet (domain ε) 1) (m := μ) (f := u)
      (derivativeCLM (domain ε) m (j := 0) (n := 1) hm) (hu.integrable hω) x.1
  rw [hs, firstJet_value, hrep x hx]

variable [SigmaFinite μ]

def jetFrequency (D : KernelData ε m) (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m)
    (x : ℝ) (n : ℕ) (k : Fin (n+1) → ℝ) :=
  phase ((∑ i, k i)*x) • D.result hω k (fun i => u (k i))

def jetSeries (μ : Measure ℝ) (D : KernelData ε m) (hω : 0 ≤ ω)
    (u : ℝ → Jet (domain ε) m) (x : ℝ) : Jet (domain ε) m :=
  ∑' n, ∫ k, jetFrequency D hω u x n k ∂frequencies (Fin (n+1)) μ

theorem jetFrequency_measurable (D : KernelData ε m) (hu : Data μ ω u)
    (hω : 0 ≤ ω) (x : ℝ) (n : ℕ) :
    AEStronglyMeasurable (jetFrequency D hω u x n) (frequencies (Fin (n+1)) μ) := by
  have hp : Measurable (fun k : Fin (n+1) → ℝ => phase ((∑ i, k i)*x)) := by
    unfold phase
    fun_prop
  exact hp.aestronglyMeasurable.smul
    (result_measurable (ι := Fin (n+1)) (μ := μ) D hω hu.strong)

theorem jetSeries_bound (D : KernelData ε m) (hu : Data μ ω u)
    (hω : 0 ≤ ω) (hs : mass μ ω (fun k => firstJet D.order (u k)) < 1/8) (x : ℝ) :
    let F := jetFrequency D hω u x
    (∀ n, Integrable (F n) (frequencies (Fin (n+1)) μ)) ∧
    Summable (fun n => ∫ k, ‖F n k‖ ∂frequencies (Fin (n+1)) μ) ∧
    HasSum (fun n => ∫ k, F n k ∂frequencies (Fin (n+1)) μ) (jetSeries μ D hω u x) := by
  intro F
  have hfirst : weightedMass μ (fun _ => 1) ω (fun k => firstJet D.order (u k)) < 1/8 := by
    simpa only [weightedMass, mass, one_mul] using hs
  obtain ⟨hi,hg⟩ := all_orders_summable D hω hu.unitWeight hfirst
  have hle (n : ℕ) (k : Fin (n+1) → ℝ) : ‖F n k‖ ≤ outputCost D (fun _ => 1) hω u k := by
    simp only [F, jetFrequency, norm_smul, norm_phase, outputCost, Finset.prod_const_one,
      one_mul]
    exact norm_le_A hω _ _
  have hI (n : ℕ) : Integrable (F n) (frequencies (Fin (n+1)) μ) :=
    (hi n).mono' (jetFrequency_measurable D hu hω x n) (Eventually.of_forall (hle n))
  have hsum := Summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => integral_mono (hI n).norm (hi n) (hle n)) hg
  exact ⟨hI,hsum,(Summable.of_norm_bounded hsum
    (fun _ => norm_integral_le_integral_norm _)).hasSum⟩

omit [SigmaFinite μ] in
theorem jetFrequency_zero (D : KernelData ε m) (hq : D.q = fun t => (p t:ℂ))
    (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m) (x : ℝ) (y : domain ε)
    (n : ℕ) (k : Fin (n+1) → ℝ) :
    coordCLM (domain ε) m 0 y (jetFrequency D hω u x n k) =
      diagonal D.α D.c D.χ p ω (fun k => firstJet D.order (u k)) (x,y) n k := by
  rw [jetFrequency, map_smul, smul_eq_mul, coordCLM_apply]
  let T := D.tuple hω k (fun i => u (k i))
  refine (congrArg (fun a => phase ((∑ i, k i)*x) * a) (T.output_apply y)).trans ?_
  change phase ((∑ i, k i)*x) *
    mode D.α D.c D.χ D.q ω k (fun i => value 0 (u (k i))) y = _
  simp only [hq, diagonal, spectral, firstJet_value]

def graphDifference (K : ℝ → ℝ → ℝ) (ω : ℝ) (p : ℝ → ℝ) (f : Field) (x y : ℝ) :=
  GraphLevel.graphPotential K ω p f (x,y) - GraphLevel.graphPotential K ω p 0 (x,y)

theorem jetSeries_zero (D : KernelData ε m) (hq : D.q = fun t => (p t:ℂ))
    (hK : Agrees K D.α D.c D.χ)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hs : mass μ ω (fun k => firstJet D.order (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f) (x : ℝ) (y : domain ε) :
    coord (domain ε) m 0 (jetSeries μ D hω u x) y =
      (graphDifference K ω p f x y:ℂ) := by
  obtain ⟨hi,_,hseries⟩ := jetSeries_bound D hu hω (by linarith) x
  let L := coordCLM (domain ε) m 0 y
  have he (n : ℕ) :
      L (∫ k, jetFrequency D hω u x n k ∂frequencies (Fin (n+1)) μ) =
        ∫ k, diagonal D.α D.c D.χ p ω (fun k => firstJet D.order (u k)) (x,y) n k
          ∂frequencies (Fin (n+1)) μ := by
    rw [← L.integral_comp_comm (hi n)]
    exact integral_congr_ae (Eventually.of_forall (jetFrequency_zero D hq hω u x y n))
  have hjet := L.hasSum hseries
  simp only [he] at hjet
  have hp : Profile (domain ε) (fun t => (p t:ℂ)) D.Q := by
    simpa [hq] using D.weight.profile (Nat.zero_le m)
  have hc : Continuous p := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.comp hp.continuous
  have hb : ∀ t, |p t| ≤ D.Q := by simpa using hp.bound
  have h₀ : ∀ t ∉ domain ε, p t = 0 := fun t ht => by simpa using hp.support t ht
  have hh := synthesis (x := (x,(y:ℝ))) D.ha D.hb D.hc hK D.cutoff D.bound hc hb h₀
    (hu.firstJet_data hω D.order) hω Nat.zero_lt_one D.upper y.property hf
    (hrep.firstJet_rep hu hω D.order) hs
  exact hjet.unique hh.2.2.1

/-- First-order smallness and an arbitrary finite m-th coefficient mass
suffice to differentiate the actual graph difference vertically m times. -/
theorem graph_vertical (D : KernelData ε m) (hq : D.q = fun t => (p t:ℂ))
    (hK : Agrees K D.α D.c D.χ)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hs : mass μ ω (fun k => firstJet D.order (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f) (x : ℝ) :
    ContDiffOn ℝ m (graphDifference K ω p f x) (domain ε) ∧
      ∀ i : Fin (m+1), ∀ y : domain ε,
        coord (domain ε) m i (jetSeries μ D hω u x) y =
          iteratedDerivWithin i.val (fun t => (graphDifference K ω p f x t:ℂ)) (domain ε) y := by
  let v := jetSeries μ D hω u x
  obtain ⟨hl,hd⟩ := domain_geometry D.small D.upper
  have he : EqOn (Compactness.rep (coord (domain ε) m 0 v))
      (fun t => (graphDifference K ω p f x t:ℂ)) (domain ε) := by
    intro t ht
    rw [Compactness.rep_of_mem _ ht]
    exact jetSeries_zero D hq hK hu hω hs hf hrep x ⟨t,ht⟩
  constructor
  · have hcx := (contDiffOn_rep _ m hl hd v).congr he.symm
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp_contDiffOn hcx
  · intro i y
    exact (coord_eq_deriv _ _ hl hd v i y).trans (iteratedDerivWithin_congr he y.property)

end GsqgSingular.GraphKernel
