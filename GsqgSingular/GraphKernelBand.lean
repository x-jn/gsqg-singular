/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelFrozen
public import GsqgSingular.BandDensity

@[expose] public section

/-!
# The linearized graph and the two-sided spectral measure

The weight of the free slot and the infinitesimal generator use
the same two-sided space as the growing graph mode. The implication
from its eigenrelation holds almost everywhere.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.GraphKernel
open GraphLevel (signedDensity)

variable {α ε κ B a y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

/-- The scalar weight in the Schur bound is exactly the two-sided
spectral measure. Integrability transfers along the same identity. -/
theorem signed_tau (h : Band.Bump ε φ) (hε : ε ≤ 1/10)
    (hi : Integrable (fun t => ‖f t‖^2) (Band.both (Band.density φ))) :
    let q := fun t => (signedDensity φ t:ℂ)
    Integrable (fun y => (Real.sqrt ‖q y‖ * ‖f y‖)^2) ∧
      tau q f = Real.sqrt (∫ t, ‖f t‖^2 ∂Band.both (Band.density φ)) := by
  intro q
  have he (t : ℝ) : ‖q t‖ = Band.evenBump φ t ^ 2 := by
    unfold q
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases le_total t 0 with ht|ht
    · simp [signedDensity,Band.evenBump,h.left_zero hε ht,abs_pow]
    · simp [signedDensity,Band.evenBump,h.left_zero hε (neg_nonpos.mpr ht),abs_pow]
  have he' : (fun t => (Real.sqrt ‖q t‖ * ‖f t‖)^2) =
      fun t => (Band.evenBump φ t)^2 • (‖f t‖^2) := by
    funext t
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), he, smul_eq_mul]
  rw [tau, he', h.graph_integral hε]
  exact ⟨(h.graph_integrable hε).mp hi, rfl⟩

theorem signed_row (h : Band.Bump ε φ) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ)
    (α y : ℝ) (f : ℝ → ℂ) :
    blockDensity α κ y (fun t => (signedDensity φ t:ℂ) * f t) =
      fun t => Band.evenBump φ t ^ 2 • Band.graphRow (α-1) κ f y t := by
  funext t
  rw [blockDensity, abs_of_nonneg hκ, GraphLevel.signedDensity_eq h hε,
    Band.graphRow, Complex.real_smul]
  push_cast
  ring

theorem signed_row_integrable (h : Band.Bump ε φ) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ) :
    Integrable (blockDensity α κ y (fun t => (signedDensity φ t:ℂ) * f t)) ↔
      Integrable (Band.graphRow (α-1) κ f y) (Band.both (Band.density φ)) := by
  rw [signed_row h hε hκ, h.graph_integrable hε]

/-- The shear-adjusted generator at any nonnegative horizontal
frequency, with the same sign and normalization as the spectral pencil. -/
theorem generator_action (h : Band.Bump ε φ) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ)
    (hi : Integrable (Band.graphRow (α-1) κ f y) (Band.both (Band.density φ))) (B : ℝ) :
    Integrable (blockDensity α κ y (fun t => (signedDensity φ t:ℂ) * f t)) ∧
      generator α φ κ f y - Complex.I * κ * ((B*y:ℝ):ℂ) * f y =
        Band.graphAction (Band.density φ) (α-1) κ B f y := by
  refine ⟨(signed_row_integrable h hε hκ).mpr hi, ?_⟩
  rw [generator, frozen, blockIntegral, signed_row h hε hκ, Band.graphAction,
    h.graph_integral hε]
  push_cast
  ring

/-- Replacing an almost-everywhere eigenfunction by its regular
representative preserves integrability of the rows. -/
theorem graphMode_change {ν : Measure ℝ} {q : ℝ} {g : ℝ → ℂ}
    (hm : Band.GraphMode ν q κ B a f) (he : f =ᵐ[Band.both ν] g) :
    Band.GraphMode ν q κ B a g := by
  refine ⟨MemLp.ae_eq he hm.1, fun hz => hm.2.1 (he.trans hz), ?_⟩
  filter_upwards [hm.2.2,he] with t ht ht'
  have hr : Band.graphRow q κ f t =ᵐ[Band.both ν] Band.graphRow q κ g t := by
    filter_upwards [he] with u hu
    rw [Band.graphRow, Band.graphRow, hu]
  refine ⟨ht.1.congr hr, ?_⟩
  simpa only [Band.graphAction, integral_congr_ae hr, ht'] using ht.2

theorem graphMode_generator (h : Band.Bump ε φ) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ)
    (hm : Band.GraphMode (Band.density φ) (α-1) κ B a f) :
    ∀ᵐ y ∂Band.both (Band.density φ),
      Integrable (blockDensity α κ y (fun t => (signedDensity φ t:ℂ) * f t)) ∧
      generator α φ κ f y - Complex.I * κ * ((B*y:ℝ):ℂ) * f y =
        ((κ*a:ℝ):ℂ) * f y := by
  filter_upwards [hm.2.2] with y hy
  obtain ⟨hi,he⟩ := generator_action h hε hκ hy.1 B
  exact ⟨hi,he.trans hy.2⟩

open Horizontal Horizontal.VerticalJet

/-- On a bump with both active intervals, equality for the spectral
measure extends to all four endpoints by continuity. -/
theorem signed_eqOn {g : ℝ → ℂ} (h : Band.Bump ε φ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (he : f =ᵐ[Band.both (Band.density φ)] g)
    (hf : ContinuousOn f (domain ε)) (hg : ContinuousOn g (domain ε)) :
    EqOn f g (domain ε) := by
  have ha := (h.graph_ae hε).mp he
  have hh (l r : ℝ) (hl : l < r) (hs : Icc l r ⊆ domain ε)
      (hi : ∀ t ∈ Ioo l r, |(|t| - 1)| < ε) : EqOn f g (Icc l r) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ := volume) hl.ne _ (hf.mono hs) (hg.mono hs)
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact ht ((h.even_active hε t).mpr (hi _ ht'))
  apply Set.EqOn.union
  · refine hh _ _ (by linarith) (fun _ ht => Or.inl ht) ?_
    intro t ht
    rw [abs_of_nonpos (by linarith [ht.2] : t ≤ 0)]
    exact abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · refine hh _ _ (by linarith) (fun _ ht => Or.inr ht) ?_
    intro t ht
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

variable {m : ℕ} {Q : ℝ}

/-- The true singleton graph coefficient regarded as a finite jet. -/
abbrev single (ha : 1 < α) (hb : α < 2) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hm : 0 < m) (hq : ProfileJet ε m (fun t => (signedDensity φ t:ℂ)) Q)
    (κ : ℝ) (v : Jet (domain ε) m) : Tuple (Fin 1) m :=
  ⟨α, greenConstant α, ε, 1, Q, fun _ => 1, fun t => (signedDensity φ t:ℂ),
    fun _ => κ, fun _ => v, ha, hb, (greenConstant_pos ha hb).le,
    h₀, hε, zero_le_one, hm, measurable_const, by simp, hq⟩

theorem single_generator (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hm : 0 < m)
    (hq : ProfileJet ε m (fun t => (signedDensity φ t:ℂ)) Q)
    (κ : ℝ) (v : Jet (domain ε) m) (hy : y ∈ domain ε) :
    value 0 ((Complex.I*κ) • (single ha hb h₀ hε hm hq κ v).output) y =
      generator α φ κ (value 0 v) y := by
  let T := single ha hb h₀ hε hm hq κ v
  have he := (linear_multiplier ha hb h hε hy 1 (fun _ : Fin 1 => κ)
    (fun _ => value 0 v) (value_measurable _ _) (fun _ => value_le 0 v _)).2
  rw [one_mul] at he
  rw [value, Compactness.rep_of_mem _ hy, component_eq _ _ (Nat.zero_le _),
    map_smul, smul_apply, smul_eq_mul]
  change Complex.I * κ * (coord (domain T.ε) m 0 T.output ⟨y,hy⟩) = _
  rw [T.output_apply, generator]
  exact congrArg (Complex.I * κ * ·) he

/-- The generator eigenrelation in the jet, with equality including
all vertical derivatives at the four endpoints. -/
theorem graphMode_jet (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hq : ProfileJet ε m (fun t => (signedDensity φ t:ℂ)) Q)
    (v : Jet (domain ε) m)
    (he : Band.GraphMode (Band.density φ) (α-1) κ 0 a (value 0 v)) :
    (Complex.I*κ) • (single ha hb h₀ hε hm hq κ v).output = ((κ*a:ℝ):ℂ) • v := by
  let U : Jet (domain ε) m := (Complex.I*κ) • (single ha hb h₀ hε hm hq κ v).output
  let V := ((κ*a:ℝ):ℂ) • v
  have hh : value 0 U =ᵐ[Band.both (Band.density φ)] value 0 V := by
    filter_upwards [graphMode_generator h hε hκ he] with t ht
    by_cases hy : t ∈ domain ε
    · rw [show value 0 U t = _ from single_generator ha hb h h₀ hε hm hq κ v hy]
      have hE : generator α φ κ (value 0 v) t = ((κ*a:ℝ):ℂ) * value 0 v t := by
        simpa using ht.2
      rw [hE, value, value, Compactness.rep_of_mem _ hy, Compactness.rep_of_mem _ hy]
      simp only [V, map_smul, smul_apply, smul_eq_mul]
    · simp [value, Compactness.rep, hy]
  have hUV := signed_eqOn h h₀ hε hh (continuousOn_rep _ _) (continuousOn_rep _ _)
  obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
  apply coord_zero_injective _ _ hl hd
  apply ContinuousMap.ext
  intro t
  have hT := hUV t.property
  rw [value, value, Compactness.rep_of_mem _ t.property, Compactness.rep_of_mem _ t.property,
    component_eq _ _ (Nat.zero_le _)] at hT
  exact hT

/-- Any Cᵐ representative of a spectral graph mode gives a nonzero
eigenvector of the differentiated singleton Taylor coefficient. -/
theorem graphMode_jet_of_rep (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ) (hm : 0 < m)
    (he : Band.GraphMode (Band.density φ) (α-1) κ 0 a f)
    (v : Jet (domain ε) m) (hv : f =ᵐ[Band.both (Band.density φ)] value 0 v) :
    v ≠ 0 ∧ ∃ Q : ℝ, ∃ hq : ProfileJet ε m (fun t => (signedDensity φ t:ℂ)) Q,
      (Complex.I*κ) • (single ha hb h₀ hε hm hq κ v).output = ((κ*a:ℝ):ℂ) • v := by
  obtain ⟨Q,hq⟩ := signed_profileJet h m
  refine ⟨?_, Q, hq, graphMode_jet ha hb h h₀ hε hκ hm hq v (graphMode_change he hv)⟩
  intro hz
  apply he.2.1
  filter_upwards [hv] with t ht
  simp [ht,hz,value,Compactness.rep]

end GsqgSingular.GraphKernel
