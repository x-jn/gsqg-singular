/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Linear
public import GsqgSingular.Horizontal.Reality

@[expose] public section

/-!
# The actual normalized graph nonlinearity

The kernel data and its finite jet constant are obtained from the bump
and the exponent. For a real graph specified by its Fourier symmetry,
the potential increment is exactly the synthesis of the analytic map.
Its derivative at the origin is the prescribed frozen multiplier.
-/

noncomputable section
open MeasureTheory
namespace GsqgSingular.Horizontal.KernelData
open VerticalJet StarProduct Weights
open GraphKernel (greenConstant)

variable {m : ℕ} {ε α : ℝ} {φ χ : ℝ → ℝ}

theorem paired_jet (h : Band.Bump ε φ) (m : ℕ) :
    ∃ Q, GraphKernel.ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y : ℂ)) Q :=
  GraphKernel.profileJet_exists
    (Complex.ofRealCLM.contDiff.comp ((GraphLevel.signedDensity_smooth h).of_le
      (by simp)))
    (fun _ hy => by simp [GraphKernel.signed_support h hy])

/-- The cutoff acts on the horizontal variable only. For finite cutoffs
the vertical factor is already one throughout the displacement range. -/
def paired (ha : 1 < α) (hb : α < 2) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (h : Band.Bump ε φ) (hc : Measurable χ) (hbχ : ∀ r, |χ r| ≤ 1) :
    KernelData ε m :=
  ⟨α,greenConstant α,(paired_jet h m).choose,χ,fun y => (GraphLevel.signedDensity φ y : ℂ),
    ha,hb,(GraphKernel.greenConstant_pos ha hb).le,he,he',hm,hc,hbχ,(paired_jet h m).choose_spec⟩

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {μ : Measure ℝ} {W : Weights T}

set_option synthInstance.maxHeartbeats 120000

set_option maxHeartbeats 800000 in
/-- This includes d = ∞ and every d ≥ 8 by the two agreements for the
physical kernel. No real-valued representative is required as data. -/
theorem paired_identity [SigmaFinite μ] [μ.IsNegInvariant]
    {ha : 1 < α} {hb : α < 2} {he : 0 < ε} {he' : ε ≤ 1/10}
    {hm : 0 < m} {h : Band.Bump ε φ} {hc : Measurable χ} {hbχ : ∀ r, |χ r| ≤ 1}
    (R : (paired ha hb he he' hm h hc hbχ).Response W μ)
    {K : ℝ → ℝ → ℝ} (hK : GraphKernel.Agrees K α (greenConstant α) χ)
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    (hs : Hermitian u) (x : Point) (hx : x.2 ∈ domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (R.apply u)) x.1 t) ⟨x.2,hx⟩ =
      ((GraphLevel.graphPotential K (W.ω t) (GraphLevel.signedDensity φ) (graph u t) x -
        GraphLevel.graphPotential K (W.ω t) (GraphLevel.signedDensity φ) 0 x : ℝ) : ℂ) :=
  R.identity (q := GraphLevel.signedDensity φ) rfl hK ht hu
    (graph_measurable u t) (hs.represents t) x hx

set_option maxHeartbeats 800000 in
/-- At the full kernel the actual derivative agrees almost everywhere
with the singular frozen operator for every time and both components. -/
theorem paired_linearization
    {ha : 1 < α} {hb : α < 2} {he : 0 < ε} {he' : ε ≤ 1/10}
    {hm : 0 < m} {h : Band.Bump ε φ}
    (R : (paired ha hb he he' hm h (χ := fun _ => 1) measurable_const
      (by simp)).Response W μ) (u : Strip W μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
      coord (domain ε) m 0 (coeff (fderiv ℂ R.apply 0 u) k t) y =
        GraphKernel.linearSymbol α φ (W.ω t) (atTime u t) y k := by
  rw [R.derivative_zero.fderiv]
  exact R.frozen h rfl rfl rfl u

end GsqgSingular.Horizontal.KernelData
