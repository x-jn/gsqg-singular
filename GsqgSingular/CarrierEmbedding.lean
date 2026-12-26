/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierHomology
public import GsqgSingular.CarrierSize
public import GsqgSingular.HyperplaneResolventBasic

@[expose] public section

/-!
# From the L² graph equation to pointwise harmonic equations

The output at every differentiability order is the same representative.
The signed profile measure determines a continuous function on both
components, endpoints included. The pointwise equation also specifies
the integrability of every row on the closed set.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel Hyperplane MeasureTheory Filter
open scoped ENNReal

variable {α ε ω μ : ℝ} {φ : ℝ → ℝ} {F f g : ℝ → ℂ}
    {j : ℕ} {k : ℤ}

theorem Regular.memLp (hf : Regular ε f) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    MemLp f 2 ν := by
  obtain ⟨v,rfl⟩ := hf 0
  exact MemLp.of_bound (value_measurable 0 v).aestronglyMeasurable _
    (Eventually.of_forall fun t => value_le 0 v t)

def measureFactor (ν : Measure ℝ) : ℝ :=
  (measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹

theorem measureFactor_nonneg (ν : Measure ℝ) : 0 ≤ measureFactor ν := by
  unfold measureFactor
  positivity

theorem Regular.lp_bound (hf : Regular ε f) (h₀ : 0 < ε) (hε : ε ≤ 1 / 10) (m : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ‖(hf.memLp ν).toLp f‖ ≤ measureFactor ν * size ε m f := by
  apply Lp.norm_le_of_ae_bound (hf.size_nonneg h₀ hε)
  filter_upwards [(hf.memLp ν).coeFn_toLp] with y hy
  rw [hy]
  exact hf.le_size h₀ hε y

namespace Region
variable (H : Region α ε ω φ)
include H

theorem regular_eq (hf : Regular ε f) (hg : Regular ε g)
    (he : f =ᵐ[Band.both (Band.density φ)] g) : f = g :=
  hf.ext hg (signed_eqOn H.profile H.small H.upper he hf.continuous hg.continuous)

/-- Match all finite orders to the representative of order zero. -/
theorem simultaneous {M : ℕ → ℝ}
    (hu : ∀ m, ∃ v : Jet (domain ε) m,
      value 0 v =ᵐ[Band.both (Band.density φ)] g ∧ ‖v‖ ≤ M m) :
    ∃ f, Regular ε f ∧ f =ᵐ[Band.both (Band.density φ)] g ∧
      ∀ m, size ε m f ≤ M m := by
  choose v hv using hu
  have he (m : ℕ) : value 0 (v m) = value 0 (v 0) := by
    have ha := signed_eqOn H.profile H.small H.upper
      ((hv m).1.trans (hv 0).1.symm) (continuousOn_rep _ _) (continuousOn_rep _ _)
    exact (value_eq_cut ha).trans (value_eq_cut (u := v 0)
      (show Set.EqOn (value 0 (v 0)) (value 0 (v 0)) (domain ε) from
        fun _ _ => rfl)).symm
  refine ⟨_, fun m => ⟨v m,he m⟩,(hv 0).1,fun m => ?_⟩
  rw [←he m,size_value H.small H.upper]
  exact (hv m).2

theorem generator_continuous (hf : Regular ε f) (κ : ℝ) :
    ContinuousOn (generator α φ κ f) (domain ε) := by
  obtain ⟨v,rfl⟩ := hf 1
  obtain ⟨Q,hq⟩ := signed_profileJet H.profile 1
  let u := (Complex.I * (κ:ℂ)) •
    (single H.ha H.hb H.small H.upper (by decide : 0 < 1) hq κ v).output
  have hu : ContinuousOn (value 0 u) (domain ε) := continuousOn_rep _ _
  exact hu.congr fun _ hy => (single_generator H.ha H.hb H.profile H.small H.upper
    (by decide : 0 < 1) hq κ v hy).symm

theorem generator_row (hf : Regular ε f) (κ : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    Integrable (Band.graphRow (α-1) κ f y) (Band.both (Band.density φ)) ∧
      generator α φ κ f y = Band.graphAction (Band.density φ) (α-1) κ 0 f y := by
  obtain ⟨v,rfl⟩ := hf 0
  have h (l : ℝ) (hl : 0 ≤ l) :
      Integrable (Band.graphRow (α-1) l (value 0 v) y) (Band.both (Band.density φ)) ∧
        generator α φ l (value 0 v) y =
          Band.graphAction (Band.density φ) (α-1) l 0 (value 0 v) y := by
    have he := (linear_multiplier H.ha H.hb H.profile H.upper hy 1
      (fun _ : Fin 1 => l) (fun _ => value 0 v) (value_measurable _ _)
      (fun _ => value_le 0 v _)).1
    rw [one_mul] at he
    have hi := (signed_row_integrable H.profile H.upper hl).mp he
    exact ⟨hi,by simpa using (generator_action H.profile H.upper hl hi 0).2⟩
  rcases le_total 0 κ with hκ | hκ
  · exact h _ hκ
  · have he := h (-κ) (neg_nonneg.mpr hκ)
    have hn : generator α φ (-κ) (value 0 v) y = -generator α φ κ (value 0 v) y := by
      simp only [GraphKernel.generator,GraphKernel.frozen,GraphKernel.blockIntegral,
        GraphKernel.blockDensity,abs_neg,Complex.ofReal_neg,mul_neg,neg_mul]
    rw [graphRow_neg_frequency,graphAction_neg_frequency,hn,neg_inj] at he
    exact he

theorem equation_iff (hF : Regular ε F) (hf : Regular ε f) :
    Equation α ε ω μ φ j k F f ↔
      ResolventEquation (Band.density φ) (α-1) (ω*k) (j*(ω*μ))
        (fun z => Complex.I * ((ω*k : ℝ):ℂ) * F z) f := by
  constructor
  · intro he
    filter_upwards [signed_ae_domain H.profile H.upper] with y hy
    obtain ⟨hi,hg⟩ := H.generator_row hf (ω*k) hy
    refine ⟨hi,?_⟩
    rw [←hg,he y hy,add_sub_cancel_left]
  · intro he
    apply signed_eqOn H.profile H.small H.upper
    · filter_upwards [signed_ae_domain H.profile H.upper,he] with y hy hy'
      rw [(H.generator_row hf (ω*k) hy).2,←hy'.2]
      ring
    · exact continuousOn_const.mul hf.continuous
    · exact (H.generator_continuous hf _).add (continuousOn_const.mul hF.continuous)

end Region
end GsqgSingular.Carrier
