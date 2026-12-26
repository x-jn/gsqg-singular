/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.GraphKernelHorizontal

@[expose] public section

/-!
# The frozen linear operator and the nonlinear remainder

The singleton frequency measure reduces to the original horizontal
measure. The derivative of the linear term is the frozen generator
at physical frequency κ = ω k. The remainder starts at degree two.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct
open GraphLevel (signedDensity)

variable {μ : Measure ℝ} {ε α ω y : ℝ} {φ : ℝ → ℝ} {m : ℕ}
  {u : ℝ → Jet (domain ε) m} {f : Field}

def frozen (α : ℝ) (φ : ℝ → ℝ) (κ : ℝ) (a : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(Band.U (Band.density φ) (α-1) y:ℂ) * a y +
    blockIntegral α κ y (fun t => (signedDensity φ t:ℂ) * a t)

def generator (α : ℝ) (φ : ℝ → ℝ) (κ : ℝ) (a : ℝ → ℂ) (y : ℝ) : ℂ :=
  Complex.I * κ * frozen α φ κ a y

def linearSymbol (α : ℝ) (φ : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (y k : ℝ) := frozen α φ (ω*k) (value 0 (u k)) y

def generatorSymbol (α : ℝ) (φ : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (y k : ℝ) := generator α φ (ω*k) (value 0 (u k)) y

theorem diagonal_first (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (x : ℝ) (k : Fin 1 → ℝ) :
    diagonal α (greenConstant α) (fun _ => 1) (signedDensity φ) ω u (x,y) 0 k =
      phase (k default * x) * linearSymbol α φ ω u y (k default) := by
  have he := (linear_multiplier ha hb h hε hy ω k (fun i => value 0 (u (k i)))
    (value_measurable _ _) (fun t => value_le _ _ t)).2
  unfold diagonal spectral
  rw [Fintype.sum_unique k]
  exact congrArg (phase (k default * x) * ·) he

theorem gradient_first (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (X : ℝ) (k : Fin 1 → ℝ) :
    gradient α (greenConstant α) (fun _ => 1) (signedDensity φ) ω u y 0 X k =
      phase (k default * (ω*X)) * generatorSymbol α φ ω u y (k default) := by
  rw [gradient, Fintype.sum_unique k, diagonal_first ha hb h hε hy, mul_comm (k default) ω]
  unfold generatorSymbol generator linearSymbol
  ring

variable [SigmaFinite μ]

theorem linear_synthesis (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (μ : Measure ℝ) [SigmaFinite μ] (x : ℝ) :
    (∫ k, diagonal α (greenConstant α) (fun _ => 1) (signedDensity φ) ω u (x,y) 0 k
      ∂frequencies (Fin 1) μ) = synth μ (linearSymbol α φ ω u y) x := by
  simp_rw [diagonal_first ha hb h hε hy]
  exact (measurePreserving_funUnique μ (Fin 1)).integral_comp'
    (fun k => phase (k*x) * linearSymbol α φ ω u y k)

theorem generator_synthesis (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (μ : Measure ℝ) [SigmaFinite μ] (X : ℝ) :
    gradientTerm μ α (greenConstant α) (fun _ => 1) (signedDensity φ) ω u y 0 X =
      synth μ (generatorSymbol α φ ω u y) (ω*X) := by
  unfold gradientTerm
  simp_rw [gradient_first ha hb h hε hy]
  exact (measurePreserving_funUnique μ (Fin 1)).integral_comp'
    (fun k => phase (k*(ω*X)) * generatorSymbol α φ ω u y k)

theorem symbols_integrable (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) :
    Integrable (linearSymbol α φ ω u y) μ ∧ Integrable (generatorSymbol α φ ω u y) μ := by
  obtain ⟨Q,hq⟩ := signed_profile h
  have hp := (GraphLevel.signedDensity_smooth h).continuous
  have hpb : ∀ t, |signedDensity φ t| ≤ Q := by simpa using hq.bound
  have hs : ∀ t ∉ domain ε, signedDensity φ t = 0 := fun _ ht => signed_support h ht
  have hc := (greenConstant_pos ha hb).le
  have hχ : Measurable (fun _ : ℝ => (1:ℝ)) := measurable_const
  have hI : Integrable (diagonal α (greenConstant α) (fun _ => 1) (signedDensity φ) ω u
      (0,y) 0) (frequencies (Fin 1) μ) :=
    (inversion (j := fun _ : Fin 1 => 0) (U := fun _ => u) ha hb hc hχ (by simp)
      hq hω hε (fun _ => hu) 0 (Nat.zero_le _) (fun _ _ => hm) hy 0).2.1
  have hG := (gradient_integral ha hb hc hχ (by simp) hp hpb hs hu hω hm hε hy 0 0).1
  have he := measurePreserving_funUnique μ (Fin 1)
  constructor
  · apply (he.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp
    refine hI.congr (Eventually.of_forall fun k => ?_)
    rw [diagonal_first ha hb h hε hy]
    simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    rfl
  · apply (he.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp
    refine hG.congr (Eventually.of_forall fun k => ?_)
    rw [gradient_first ha hb h hε hy]
    simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    rfl

/-- Actual frozen decomposition at physical X. Both sums start at
degree two. The same Q bounds every height on both closed components. -/
theorem graph_frozen (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m)
    (hf : Measurable f) (hrep : Represents μ u f) (hs : mass μ ω u ≤ 1/32) :
    ∃ Q, (∀ t, |signedDensity φ t| ≤ Q) ∧ ∀ y ∈ domain ε, ∀ X : ℝ,
      let c := greenConstant α
      let p := signedDensity φ
      let C := c * Q * ∫ z, majorant α z ∂strip
      let d := mass μ ω u
      let D := fun s => GraphLevel.graphPotential (potential α c) ω p f (ω*s,y)
      let D₀ := GraphLevel.graphPotential (potential α c) ω p 0 (0,y)
      let L := synth μ (linearSymbol α φ ω u y) (ω*X)
      let V := synth μ (generatorSymbol α φ ω u y) (ω*X)
      let R := ((D X - D₀:ℝ):ℂ) - L
      let N := ((deriv D X : ℝ):ℂ) - V
      DifferentiableAt ℝ D X ∧
      HasSum (fun n => ∫ k, diagonal α c (fun _ => 1) p ω u (ω*X,y) (n+1) k
        ∂frequencies (Fin (n+1+1)) μ) R ∧
      HasSum (fun n => gradientTerm μ α c (fun _ => 1) p ω u y (n+1) X) N ∧
      ‖R‖ ≤ C * (8*d)^2 * (1-8*d)⁻¹ ∧ ‖N‖ ≤ C * (16*d)^2 * (1-16*d)⁻¹ := by
  obtain ⟨Q,hq⟩ := signed_profile h
  have hp := (GraphLevel.signedDensity_smooth h).continuous
  have hpb : ∀ t, |signedDensity φ t| ≤ Q := by simpa using hq.bound
  have hs' : ∀ t ∉ domain ε, signedDensity φ t = 0 := fun _ ht => signed_support h ht
  have hc := (greenConstant_pos ha hb).le
  have hχ : Measurable (fun _ : ℝ => (1:ℝ)) := measurable_const
  refine ⟨Q, hpb, ?_⟩
  intro y hy X c p C d D D₀ L V R N
  have hK := agrees_full α (greenConstant α)
  obtain ⟨_,_,_,hR,hRb⟩ := synthesis (x := (ω*X,y)) ha hb hc hK hχ (by simp) hp hpb hs'
    hu hω hm hε hy hf hrep hs
  obtain ⟨_,hD,hN⟩ := horizontal ha hb hc hK hχ (by simp) hp hpb hs'
    hu hω hm hε hy hf hrep hs X
  have hNb := horizontal_error ha hb hc hK hχ (by simp) hp hpb hs'
    hu hω hm hε hy hf hrep hs X
  have hN' := (hasSum_nat_add_iff' 1).mpr hN
  simp only [Finset.sum_range_one, generator_synthesis ha hb h hε hy] at hN' hNb
  simp only [linear_synthesis ha hb h hε hy] at hR hRb
  refine ⟨hD.differentiableAt, hR, hN', hRb.trans_eq ?_, hNb⟩
  unfold C c d
  ring

end GsqgSingular.GraphKernel
