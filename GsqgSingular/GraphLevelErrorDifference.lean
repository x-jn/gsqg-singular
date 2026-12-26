/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelErrorPhysical
public import GsqgSingular.GraphKernelLinear

@[expose] public section

/-!
# Periodic graph error in the weighted total-order space

The projection removes only the zero output frequency. In particular
none of the input frequencies have been deleted before convolution.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ} {ε α L δ : ℝ} {μ : Measure ℝ} {W : Weights T}

set_option synthInstance.maxHeartbeats 120000

theorem projection_mass (u : Strip W μ ε m) :
    W.mass μ (Mixed.nonzero (coeff u)) ≤ W.mass μ (coeff u) := by
  refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_
  by_cases hk : k = 0
  · subst k
    rw [Mixed.nonzero_zero,envelope,pack_zero,norm_zero]
    exact W.envelope_nonneg _ _
  · rw [Mixed.nonzero_apply _ hk]

theorem projected_finite (u : Strip W μ ε m) : W.Finite μ (Mixed.nonzero (coeff u)) :=
  ⟨(finite_coeff u).measurable.indicator (measurableSet_singleton _).compl,
   (projection_mass u).trans_lt (finite_coeff u).finite⟩

def project (u : Strip W μ ε m) := (projected_finite u).toSpace

theorem project_coeff (u : Strip W μ ε m) :
    coeff (project u) =ᵐ[μ] Mixed.nonzero (coeff u) :=
  coeff_toSpace (projected_finite u)

theorem norm_project (u : Strip W μ ε m) : ‖project u‖ ≤ ‖u‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
  rw [project,norm_toSpace,← mass_coeff]
  exact projection_mass u

variable [FirstCountableTopology T]

/-- The physical expression whose lift is bounded in (nl:perdiff). -/
def errorPotential (α L δ ω : ℝ) (p : ℝ → ℝ) (f : Field) (x : Point) :=
  graphPotential (onPeriod L (periodicKernel α δ)) ω p f x -
  graphPotential (Riesz.G α) ω p f x

/-- A physical representative of the difference, with both norm bounds
and all observation points evaluated on the same representative. -/
structure Realizes (α L δ : ℝ) (p : ℝ → ℝ) (C : ℝ)
    (F : Strip W μ ε m → Strip W μ ε m) : Prop where
  analytic : ∀ u, ‖u‖ ≤ 1/32 → AnalyticAt ℂ F u
  physical : ∀ (u v : Strip W μ ε m), ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 →
    ∀ (t : T) (f g : Field), Measurable f → Measurable g →
    GraphKernel.Represents μ (atTime u t) f → GraphKernel.Represents μ (atTime v t) g →
    ∀ (x : Point) (hx : x.2 ∈ domain ε),
      coord (domain ε) m 0 (synth μ (coeff (F u - F v)) x.1 t) ⟨x.2,hx⟩ =
        ((errorPotential α L δ (W.ω t) p f x - errorPotential α L δ (W.ω t) p g x : ℝ) : ℂ)
  full : ∀ u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖F u - F v‖ ≤ C * L^(1-α) * ‖u-v‖
  projected : ∀ u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖project (F u - F v)‖ ≤ C * L^(1-α) * ‖u-v‖

set_option maxHeartbeats 1300000 in
theorem Family.Represents.realizes [SigmaFinite μ] {D : Family ε m}
    {P : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}
    (h : D.Represents W μ P) {p : ℝ → ℝ} (hp : D.q = fun y => (p y:ℂ))
    (hw : ∀ t, W.w t ≤ 1) :
    Realizes D.α D.L D.δ p (Family.lipschitzCost m D.α D.Q (1/32)) P.sum := by
  refine ⟨fun u hu => h.bounds.analytic (by linarith),?_,?_,?_⟩
  · intro u v hu hv t f g hf hg hfu hgv x hx
    exact h.physical_sub hp (hw t) hu hv hf hg hfu hgv x hx
  · exact fun _ _ hu hv => h.periodic_difference (by norm_num : (8:ℝ)*(1/32) < 1) hu hv
  · intro u v hu hv
    exact (norm_project _).trans
      (h.periodic_difference (by norm_num : (8:ℝ)*(1/32) < 1) hu hv)

/-- A family sharing the signed profile of the infinite-strip kernel. -/
def fromProfile (H : Period α L δ) (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m)
    {p : ℝ → ℝ} {Q : ℝ} (hQ : GraphKernel.ProfileJet ε m (fun y => (p y:ℂ)) Q) :
    Family ε m :=
  ⟨⟨α,GraphKernel.greenConstant α,Q,fun _ => 1,fun y => (p y:ℂ),H.ha,H.hb,
    (GraphKernel.greenConstant_pos H.ha H.hb).le,he,he',hm,measurable_const,
    fun _ => by simp,hQ⟩,L,δ,H⟩

set_option maxHeartbeats 1500000 in
/-- Periodic error estimate (nl:perdiff) for the true periodic Green
function. The constant is independent of the period, the physical scale,
the measure, the time weights and the horizontal scale. -/
theorem periodic_difference (ha : 1 < α) (hb : α < 2)
    {φ : ℝ → ℝ} (hφ : Band.Bump ε φ) (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < δ → 64 < L → δ*L = 2*Real.pi →
      ∀ (μ : Measure ℝ) [SigmaFinite μ], SumMeasure μ →
      ∀ W : Weights T, (∀ t, W.w t ≤ 1) →
      ∃ F : Strip W μ ε m → Strip W μ ε m, Realizes α L δ (signedDensity φ) C F := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet hφ m
  refine ⟨Family.lipschitzCost m α Q (1/32),?_,?_⟩
  · have hq := (hQ.profile (Nat.zero_le _)).nonneg
    have hc := errorSize_nonneg ha hb
    have hα := sub_pos.mpr ha
    unfold Family.lipschitzCost Series.majorant
    exact tsum_nonneg fun _ => by positivity
  intro L δ hd hL hs μ _ hμ W hw
  let D := fromProfile ⟨ha,hb,hd,hL,hs⟩ he he' hm hQ
  obtain ⟨P,hP⟩ := D.series_exists W hμ hw
  exact ⟨P.sum,hP.realizes rfl hw⟩

end GsqgSingular.GraphLevel.ErrorMode
