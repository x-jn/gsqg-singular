/- Jianuo Xu, 2026. CC BY 4.0.
   The common strip calculation also occurs in GraphKernelLinear.lean. -/
module

public import GsqgSingular.GraphLevelModeIdentity
public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.RieszMode

@[expose] public section

/-!
# The degree-one periodic correction and the physical block multiplier
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real

namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet
open GraphKernel (strip delta greenConstant)

variable {α L δ v ε B Q y : ℝ} {q u : ℝ → ℂ} {φ : ℝ → ℝ}

theorem Period.vertical (H : Period α L δ) (hv : |v| ≤ 3) : |δ*v| < π := by
  rw [abs_mul,abs_of_pos H.hd]
  linarith only [H.hs,mul_lt_mul_of_pos_left (by linarith [H.hl] : |v| < L/2) H.hd]

theorem modeError_integral (H : Period α L δ) (κ : ℝ) (hv : |v| ≤ 3) (hne : v ≠ 0) :
    (∫ r : ℝ, Riesz.wave κ r * (periodError α L δ r v : ℂ)) = Riesz.modeError α δ κ v := by
  have hi := Riesz.periodicMode_integrable H.ha H.hb H.hd H.hs κ (H.vertical hv) hne
  have hg := Riesz.horizontal_integrable H.ha H.hb κ hne
  have he : (fun r : ℝ => Riesz.wave κ r * (periodError α L δ r v : ℂ)) =
      fun r => (periodInterval L).indicator (Riesz.periodicIntegrand α δ κ v) r -
        Riesz.wave κ r * (Riesz.G α r v : ℂ) := by
    funext r
    by_cases hr : r ∈ periodInterval L <;>
      simp [periodError,onPeriod,periodicKernel,scaledKernel,Riesz.periodicIntegrand,hr,mul_sub]
  have hm : MeasurableSet (periodInterval L) := measurableSet_Icc
  change IntegrableOn _ (periodInterval L) at hi
  rw [he,integral_sub (hi.integrable_indicator hm) hg,integral_indicator hm,
    Riesz.horizontal H.ha H.hb κ hne]
  change Riesz.periodicMode α L δ κ v - _ = _
  rw [Riesz.periodicMode_eq H.ha H.hb H.hd H.hs κ (H.vertical hv) hne,add_sub_cancel_left]

def source (α L δ κ y : ℝ) (u : ℝ → ℂ) (z : Point) :=
  Riesz.wave κ z.1 * (periodError α L δ z.1 z.2 : ℂ) * u (y-z.2)

def blockDensity (α δ κ y : ℝ) (u : ℝ → ℂ) (t : ℝ) :=
  Riesz.modeError α δ κ (y-t) * u t

def blockIntegral (α δ κ y : ℝ) (u : ℝ → ℂ) := ∫ t, blockDensity α δ κ y u t

theorem source_integrable (H : Period α L δ) (κ y : ℝ)
    (hu : Measurable u) (huB : ∀ y, ‖u y‖ ≤ B) :
    Integrable (source α L δ κ y u) strip := by
  have hk := periodError_strip H.ha H.hb H.hd L
  have hm : Measurable (source α L δ κ y u) :=
    (Measurable.mul (by unfold Riesz.wave; fun_prop)
      (Complex.measurable_ofReal.comp hk.measurable)).mul
      (hu.comp (f := fun z : Point => y-z.2) (by fun_prop))
  refine ((hk.integral 3).norm.mul_const B).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [source,norm_mul,norm_mul,Riesz.wave_norm,one_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)

/-- The diagonal height is excluded only after integrability on the
joint strip has been checked. -/
theorem source_transform (H : Period α L δ) (κ : ℝ)
    (hu : Measurable u) (huB : ∀ y, ‖u y‖ ≤ B) (hs : ∀ t, u t ≠ 0 → |y-t| ≤ 3) :
    Integrable (blockDensity α δ κ y u) ∧
      (∫ z, source α L δ κ y u z ∂strip) = blockIntegral α δ κ y u := by
  let J := fun v => Riesz.modeError α δ κ v * u (y-v)
  have hi := source_integrable H κ y hu huB
  have he : (fun v => ∫ r : ℝ, source α L δ κ y u (r,v)) =ᵐ[volume.restrict (Icc (-3:ℝ) 3)] J := by
    filter_upwards [ae_restrict_of_ae ((Set.countable_singleton (0:ℝ)).ae_notMem volume),
      ae_restrict_mem measurableSet_Icc] with v hv hstrip
    change v ≠ 0 at hv
    simp only [source, J, integral_mul_const, modeError_integral H κ (abs_le.mpr hstrip) hv]
  have hS : Function.support J ⊆ Icc (-3:ℝ) 3 := by
    intro v hv
    have hn : u (y-v) ≠ 0 := fun hz => hv (by simp [J,hz])
    exact abs_le.mp (by simpa using hs _ hn)
  have hJ : Integrable J :=
    (integrableOn_iff_integrable_of_support_subset hS).mp (hi.integral_prod_right.congr he)
  have hB : blockDensity α δ κ y u = fun t => J (y-t) := by
    funext t
    simp [blockDensity,J]
  refine ⟨by rw [hB]; exact hJ.comp_sub_left y, ?_⟩
  rw [integral_prod_symm _ hi, integral_congr_ae he,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ v ∉ Icc (-3:ℝ) 3, J v = 0 from fun v hv => by_contra fun hn => hv (hS hn)),
    blockIntegral, hB, integral_sub_left_eq_self]

variable {ι : Type*} [Fintype ι] [Unique ι]

/-- The scalar linear formula before specializing the signed profile. -/
theorem mode_linear (H : Period α L δ) (ω : ℝ)
    (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (hq : Measurable q) (hQ : ∀ y, ‖q y‖ ≤ Q) (hs : ∀ t, q t ≠ 0 → |y-t| ≤ 3)
    (hm : Measurable (a default)) (hB : ∀ y, ‖a default y‖ ≤ B) :
    mode α L δ q ω k a y =
      -blockIntegral α δ 0 y q * a default y +
        blockIntegral α δ (ω * k default) y (fun t => q t * a default t) := by
  let b t := q t * a default t
  let κ := ω * k default
  have hb' : ∀ t, ‖b t‖ ≤ Q*B := fun t => (norm_mul _ _).trans_le
    (mul_le_mul (hQ t) (hB t) (norm_nonneg _) ((norm_nonneg _).trans (hQ t)))
  have hbs : ∀ t, b t ≠ 0 → |y-t| ≤ 3 := fun t ht =>
    hs t (fun hz => ht (by simp [b,hz]))
  have hi := source_integrable H 0 y hq hQ
  have hi' := source_integrable (u := b) H κ y (hq.mul hm) hb'
  have hz := (source_transform H 0 hq hQ hs).2
  have hκ := (source_transform (u := b) H κ (hq.mul hm) hb' hbs).2
  change _ = -blockIntegral α δ 0 y q * a default y + blockIntegral α δ κ y b
  have hin : Integrable (fun z => -source α L δ 0 y q z * a default y) strip := hi.neg.mul_const _
  rw [← hz, ← hκ, ← integral_neg, ← integral_mul_const, ← integral_add hin hi']
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with z hstrip
  have hv : |z.2| < 4 := (abs_le.mpr hstrip).trans_lt (by norm_num)
  have hw : Riesz.wave κ z.1 =
      Complex.exp (Complex.I * (↑(-(ω * k default * z.1)) : ℂ)) := by
    unfold Riesz.wave κ
    congr 1
    push_cast
    ring
  simp only [density, Fintype.card_unique, Nat.sub_self, coefficient, jet_apply _ _ _ _ hv,
    iteratedDeriv_zero, Fintype.prod_unique, delta, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, source, hw, b]
  simp only [Riesz.wave, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  ring

def periodicBlockDensity (α L δ κ y : ℝ) (u : ℝ → ℂ) (t : ℝ) :=
  Riesz.periodicMode α L δ κ (y-t) * u t

def periodicBlockIntegral (α L δ κ y : ℝ) (u : ℝ → ℂ) :=
  ∫ t, periodicBlockDensity α L δ κ y u t

theorem periodicBlock_eq (H : Period α L δ) (κ : ℝ)
    (hu : Measurable u) (huB : ∀ y, ‖u y‖ ≤ B) (hs : ∀ t, u t ≠ 0 → |y-t| ≤ 3) :
    Integrable (periodicBlockDensity α L δ κ y u) ∧
      periodicBlockIntegral α L δ κ y u =
        GraphKernel.blockIntegral α κ y u + blockIntegral α δ κ y u := by
  have hg := (GraphKernel.source_transform H.ha H.hb κ hu huB hs).1
  have he := (source_transform H κ hu huB hs).1
  have h : periodicBlockDensity α L δ κ y u =ᵐ[volume]
      fun t => GraphKernel.blockDensity α κ y u t + blockDensity α δ κ y u t := by
    filter_upwards [(Set.countable_singleton y).ae_notMem volume] with t ht
    unfold periodicBlockDensity GraphKernel.blockDensity blockDensity
    by_cases hz : u t = 0
    · simp [hz]
    have ht' : y-t ≠ 0 := sub_ne_zero.mpr (Ne.symm (show t ≠ y from ht))
    rw [Riesz.periodicMode_eq H.ha H.hb H.hd H.hs κ (H.vertical (hs t hz)) ht',add_mul]
  refine ⟨(hg.add he).congr h.symm,?_⟩
  rw [periodicBlockIntegral,integral_congr_ae h,integral_add hg he]
  rfl

/-- The zero frequency acting on the signed profile. -/
def periodicShear (α L δ : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  periodicBlockIntegral α L δ 0 y (fun t => (signedDensity φ t:ℂ))

theorem periodicShear_eq (H : Period α L δ) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) :
    periodicShear α L δ φ y = (Band.U (Band.density φ) (α-1) y:ℂ) +
      blockIntegral α δ 0 y (fun t => (signedDensity φ t:ℂ)) := by
  obtain ⟨M,hp⟩ := GraphKernel.signed_profile h
  have hw := GraphKernel.domain_width hε hy
  unfold periodicShear
  rw [(periodicBlock_eq H 0 hp.continuous.measurable hp.bound
    (fun t ht => hw t (by_contra fun hn => ht (hp.support _ hn)))).2,
    GraphKernel.shear_identity H.ha H.hb h hw]

/-- The first variation of the true periodic potential has its own
shear and block, including at horizontal frequency zero. -/
theorem periodic_linear (H : Period α L δ) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (hm : Measurable (a default)) (hB : ∀ t, ‖a default t‖ ≤ B) :
    let p := fun t => (signedDensity φ t:ℂ)
    let b := fun t => p t * a default t
    Integrable (periodicBlockDensity α L δ (ω*k default) y b) ∧
      GraphKernel.mode α (greenConstant α) (fun _ => 1) p ω k a y + mode α L δ p ω k a y =
        -periodicShear α L δ φ y * a default y + periodicBlockIntegral α L δ (ω*k default) y b := by
  intro p b
  have hw := GraphKernel.domain_width hε hy
  obtain ⟨M,hp⟩ := GraphKernel.signed_profile h
  have hs (t : ℝ) (ht : p t ≠ 0) : |y-t| ≤ 3 := hw t (by_contra fun hn => ht (hp.support _ hn))
  have hab (t : ℝ) : ‖b t‖ ≤ M*B := (norm_mul _ _).trans_le
    (mul_le_mul (hp.bound t) (hB t) (norm_nonneg _) hp.nonneg)
  have hbs (t : ℝ) (ht : b t ≠ 0) : |y-t| ≤ 3 :=
    hs t (fun hz => ht (by simp [b,hz]))
  have he := periodicBlock_eq (u := b) H (ω*k default) (hp.continuous.measurable.mul hm) hab hbs
  refine ⟨he.1,?_⟩
  rw [GraphKernel.mode_linear H.ha H.hb ω k a hp.continuous.measurable hp.bound hs hm hB,
    mode_linear H ω k a hp.continuous.measurable hp.bound hs hm hB,he.2,periodicShear,
    (periodicBlock_eq H 0 hp.continuous.measurable hp.bound hs).2]
  dsimp only [b,p]
  ring

/-- The formula agrees with integration in the actual periodic kernel,
before ever introducing the split into planar and correction terms. -/
theorem periodic_linear_labels (H : Period α L δ) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (hm : Measurable (a default)) (hB : ∀ t, ‖a default t‖ ≤ B) :
    let p := fun t => (signedDensity φ t:ℂ)
    let b := fun t => p t * a default t
    let K := onPeriod L (periodicKernel α δ)
    Integrable (GraphKernel.labelDensity K p ω k a y) (GraphKernel.labels (domain ε)) ∧
      (∫ r : ℝ, ∫ t in domain ε, GraphKernel.labelDensity K p ω k a y (r,t)) =
        -periodicShear α L δ φ y * a default y + periodicBlockIntegral α L δ (ω*k default) y b := by
  intro p b K
  obtain ⟨M,hp⟩ := GraphKernel.signed_profile h
  have hw := GraphKernel.domain_width hε hy
  have hE : IsCompact (domain ε) := isCompact_iff_compactSpace.mpr inferInstance
  have hA : Bounded a (fun _ => B) := by
    constructor
    · intro i
      rw [Unique.eq_default i]
      exact hm
    · intro i
      rw [Unique.eq_default i]
      exact hB
  have hi : GraphKernel.Inputs (domain ε) ω k a default 1 (fun _ => B) := by
    refine ⟨hA.measurable,le_rfl,hA.nonneg,fun t _ z _ => ?_,?_⟩
    · rw [one_mul]
      exact hA.delta_le ω k t z default
    · exact fun j hj => (hj (Unique.eq_default j)).elim
  have hF := GraphKernel.modeDensity_integrable H.ha H.hb
    (GraphKernel.greenConstant_pos H.ha H.hb).le (χ := fun _ => 1)
    measurable_const (fun _ => by simp) hp hi hy
  obtain ⟨hi',_,he⟩ := periodic_minus_full H hE.measurableSet hw hp hA hF
  have hg := (GraphKernel.mode_original_full hE.measurableSet hw hp.support hF).2
  refine ⟨hi',?_⟩
  refine Eq.trans ?_ (periodic_linear H h hε hy ω k a hm hB).2
  rw [hg,← he]
  change _ = ((∫ r : ℝ, ∫ t in domain ε, GraphKernel.labelDensity (Riesz.G α) p ω k a y (r,t)) +
    (_ - ∫ r : ℝ, ∫ t in domain ε, GraphKernel.labelDensity (Riesz.G α) p ω k a y (r,t)))
  abel

end GsqgSingular.GraphLevel.ErrorMode
