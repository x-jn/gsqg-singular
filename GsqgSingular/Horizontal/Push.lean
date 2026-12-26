/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/Push.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.Mixed
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# Pushforward of mixed-frequency coefficients (Lemma 3.1, nl:push)

Disintegrate an equivalent finite scalar measure over the frequency
sum. This avoids any Radon–Nikodym property assumption on the target
Banach space. Radon–Nikodym derivatives below are all scalar.
-/

open Filter Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace GsqgSingular.Horizontal.Push

section Push

variable {Ω E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Applying a continuous seminorm preserves absolute integrability. -/
theorem integrable_seminorm {μ : Measure Ω} {M : Ω → E}
    (hM : Integrable M μ) (p : Seminorm ℝ E) (hp : Continuous p) :
    Integrable (fun x => p (M x)) μ := by
  obtain ⟨C, _, hC⟩ := p.bound_of_continuous_normedSpace hp
  apply (hM.norm.const_mul C).mono' (hp.comp_aestronglyMeasurable hM.1)
  exact ae_of_all _ fun x => by simpa [Real.norm_of_nonneg (apply_nonneg p (M x))] using hC (M x)

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Disintegration transfers an integrable Banach-valued coefficient to
the base. It commutes with bounded multipliers on the base and contracts
all continuous seminorms on every measurable part of the base. -/
theorem disintegrate_coefficient {ρ : Measure (ℝ × Ω)} [IsFiniteMeasure ρ]
    {F : ℝ × Ω → E} (hF : Integrable F ρ) :
    ∃ G : ℝ → E, Integrable G ρ.fst ∧
      (∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
        (∫ z, φ z.1 • F z ∂ρ) = ∫ k, φ k • G k ∂ρ.fst) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ s : Set ℝ, MeasurableSet s →
        (∫ k in s, p (G k) ∂ρ.fst) ≤ ∫ z in s ×ˢ univ, p (F z) ∂ρ) := by
  refine ⟨_, hF.integral_condKernel, ?_, ?_⟩
  · intro φ hφ hbound
    have h : Integrable (fun z : ℝ × Ω => φ z.1 • F z) ρ :=
      hF.bdd_smul 1 (hφ.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun z => hbound z.1)
    rw [← Measure.integral_condKernel h]
    simp_rw [integral_smul]
  · intro p hp s hs
    have h := integrable_seminorm hF p hp
    rw [← Measure.setIntegral_condKernel_univ_right hs h.integrableOn]
    refine integral_mono_ae (integrable_seminorm hF.integral_condKernel p hp).integrableOn
      h.integral_condKernel.integrableOn (ae_restrict_of_ae ?_)
    filter_upwards [hF.condKernel_ae, h.condKernel_ae] with k hk hk'
    exact p.convexOn.map_integral_le hp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hk hk'

omit [CompleteSpace E] in
/-- Compensation for a change of scalar reference measure commutes with
every continuous real seminorm. -/
theorem seminorm_change {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (f : α → E) (p : Seminorm ℝ E) {s : Set α} (hs : MeasurableSet s) :
    (∫ x in s, p ((μ.rnDeriv ν x).toReal • f x) ∂ν) = ∫ x in s, p (f x) ∂μ := by
  simp_rw [map_smul_eq_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact setIntegral_rnDeriv_smul (f := fun x => p (f x)) h hs

/-- Push a Banach-valued coefficient through a measurable map.
The absolute continuity assumption is proved for frequency addition below. -/
theorem push {μ : Measure Ω} [SigmaFinite μ] {ν : Measure ℝ} [SigmaFinite ν]
    {S : Ω → ℝ} (hS : Measurable S) (hac : μ.map S ≪ ν)
    {M : Ω → E} (hM : Integrable M μ) :
    ∃ G : ℝ → E, Integrable G ν ∧
      (∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
        (∫ z, φ (S z) • M z ∂μ) = ∫ k, φ k • G k ∂ν) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ s : Set ℝ, MeasurableSet s →
        (∫ k in s, p (G k) ∂ν) ≤ ∫ z in S ⁻¹' s, p (M z) ∂μ) := by
  obtain ⟨ξ, hξ, hμξ, hξμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let T := fun z : Ω => (S z, z)
  have hT : Measurable T := hS.prodMk measurable_id
  let ρ := ξ.map T
  have hρ : ρ.fst ≪ ν := by
    rw [show ρ.fst = ξ.map S from Measure.fst_map_prodMk hS measurable_id]
    exact (hξμ.map hS).trans hac
  let F := fun z : Ω => (μ.rnDeriv ξ z).toReal • M z
  have hF : Integrable F ξ := (integrable_rnDeriv_smul_iff hμξ).mpr hM
  have hF' : Integrable (fun z : ℝ × Ω => F z.2) ρ := by
    have h : Integrable F (ρ.map Prod.snd) := by
      rw [show ρ.map Prod.snd = ξ.map id from Measure.snd_map_prodMk hS measurable_id,
        Measure.map_id]
      exact hF
    exact h.comp_measurable measurable_snd
  obtain ⟨G, hG, hphase, hp⟩ := disintegrate_coefficient hF'
  refine ⟨_, (integrable_rnDeriv_smul_iff hρ).mpr hG, ?_, ?_⟩
  · intro φ hφ hbound
    have hi : Integrable (fun z : ℝ × Ω => φ z.1 • F z.2) ρ :=
      hF'.bdd_smul 1 (hφ.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun z => hbound z.1)
    have he := hphase φ hφ hbound
    rw [integral_map hT.aemeasurable hi.1] at he
    calc
      _ = ∫ z, (μ.rnDeriv ξ z).toReal • (φ (S z) • M z) ∂ξ :=
        (integral_rnDeriv_smul hμξ).symm
      _ = ∫ k, φ k • G k ∂ρ.fst := by
        simp_rw [smul_comm (_ : ℝ) (_ : ℂ)]
        exact he
      _ = _ := by
        simp_rw [smul_comm (_ : ℂ) (_ : ℝ)]
        exact (integral_rnDeriv_smul hρ).symm
  · intro p hcont s hs
    rw [seminorm_change hρ G p hs]
    have h := hp p hcont s hs
    rw [setIntegral_map (hs.prod MeasurableSet.univ)
      (integrable_seminorm hF' p hcont).1 hT.aemeasurable] at h
    have hs' : T ⁻¹' (s ×ˢ (univ : Set Ω)) = S ⁻¹' s := by ext; simp [T]
    rw [hs'] at h
    exact h.trans_eq (seminorm_change hμξ M p (hS hs))
end Push

/-- Closure of allowed frequency sets up to null sets. This does not
claim invariance under translation by every real number. -/
structure FrequencyMeasure (m : Measure ℝ) : Prop where
  zero : ∀ {P : ℝ → Prop}, (∀ᵐ x ∂m, P x) → P 0
  add : ∀ {P : ℝ → Prop}, (∀ᵐ x ∂m, P x) → ∀ᵐ x ∂m, ∀ᵐ y ∂m, P (x + y)

theorem mixed_frequency : FrequencyMeasure Mixed.mixed where
  zero := by
    intro P h
    simpa using (Mixed.ae_mixed_iff.mp h).2 0
  add := by
    intro P h
    obtain ⟨hv, hi⟩ := Mixed.ae_mixed_iff.mp h
    rw [Mixed.ae_mixed_iff]
    constructor
    · have ht : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : ℤ, P (x + i) :=
        ae_all_iff.mpr fun i => (quasiMeasurePreserving_add_right volume (i : ℝ)).ae hv
      filter_upwards [ht] with x hx
      exact Mixed.ae_mixed_iff.mpr ⟨(quasiMeasurePreserving_add_left volume x).ae hv, hx⟩
    · intro i
      refine Mixed.ae_mixed_iff.mpr ⟨(quasiMeasurePreserving_add_left volume (i : ℝ)).ae hv, ?_⟩
      intro j
      simpa using hi (i + j)

theorem first_frequency (N : ℕ) (hN : 0 < N) : FrequencyMeasure (Mixed.first N hN) where
  zero := by
    intro P h
    simpa using (Mixed.ae_atoms_iff.mp h) 0
  add := by
    intro P h
    refine Mixed.ae_atoms_iff.mpr fun i => Mixed.ae_atoms_iff.mpr fun j => ?_
    simpa [add_div] using (Mixed.ae_atoms_iff.mp h) (i + j)

variable {m : Measure ℝ} [SigmaFinite m]

/-- For any finite arity the sum map takes values a.e. in each set of
full frequency measure. The n=0 case uses the atom at zero. -/
theorem FrequencyMeasure.ae_sum (hm : FrequencyMeasure m) (n : ℕ)
    {P : ℝ → Prop} (hP : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂m, P x) :
    ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), P (∑ i, k i) := by
  induction n generalizing P with
  | zero =>
    exact ae_of_all _ fun k => by simpa using hm.zero h
  | succ n ih =>
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).symm
    have hp : MeasurableSet {k : Fin (n+1) → ℝ | P (∑ i, k i)} :=
      (show Measurable (fun k : Fin (n+1) → ℝ => ∑ i, k i) by fun_prop) hP
    rw [← e.map_eq, ae_map_iff e.measurable.aemeasurable hp]
    refine (Measure.ae_prod_iff_ae_ae (e.measurable hp)).mpr ?_
    filter_upwards [hm.add h] with x hx
    have hs : MeasurableSet {y | P (x + y)} :=
      (show Measurable (fun y : ℝ => x + y) by fun_prop) hP
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.sum_univ_succ, Fin.insertNth_zero] using ih hs hx

/-- Absolute continuity of the pushforward of the full product measure.
It generally has infinite mass over each positive-measure set of outputs. -/
theorem FrequencyMeasure.map_sum_ac (hm : FrequencyMeasure m) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => m)).map (fun k => ∑ i, k i) ≪ m := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.map_apply (by fun_prop) hs, measure_eq_zero_iff_ae_notMem]
  exact hm.ae_sum n (P := fun k => k ∉ s) hs.compl (measure_eq_zero_iff_ae_notMem.mp hz)

/-- The n-fold nonnegative convolution density with respect to the
frequency measure, defined by the pushforward under addition. -/
def star {n : ℕ} (m : Measure ℝ) (h : Fin n → ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  let μ := Measure.pi (fun _ : Fin n => m)
  ((μ.withDensity (fun k => ∏ i, h i (k i))).map (fun k => ∑ i, k i)).rnDeriv m

/-- Characterization of the scalar convolution for every measurable
output region. No summability assumption on h is needed. -/
theorem FrequencyMeasure.setLIntegral_star (hm : FrequencyMeasure m)
    {n : ℕ} (h : Fin n → ℝ → ℝ≥0∞) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in s, star m h x ∂m) =
      ∫⁻ k in (fun k => ∑ i, k i) ⁻¹' s, ∏ i, h i (k i) ∂Measure.pi (fun _ : Fin n => m) := by
  let μ := Measure.pi (fun _ : Fin n => m)
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  let H := fun k : Fin n → ℝ => ∏ i, h i (k i)
  have hac : (μ.withDensity H).map S ≪ m :=
    ((withDensity_absolutelyContinuous μ H).map hS).trans (hm.map_sum_ac n)
  exact (Measure.setLIntegral_rnDeriv hac s).trans
    ((Measure.map_apply hS hs).trans (withDensity_apply H (hS hs)))

/-- A strengthening of Lemma 3.1 with arbitrary bounded measurable tests.
This also provides the setwise compatibility needed in Remark 3.2. -/
theorem FrequencyMeasure.pushforward_tests (hm : FrequencyMeasure m)
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M : (Fin n → ℝ) → E} {g : Fin n → ℝ → ℝ}
    (hM : AEStronglyMeasurable M (Measure.pi (fun _ : Fin n => m)))
    (hg : ∀ i, Integrable (g i) m)
    (hbound : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ‖M k‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → E, Integrable G m ∧
      (∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
        (∫ k, φ (∑ i, k i) • M k ∂Measure.pi (fun _ : Fin n => m)) =
          ∫ k, φ k • G k ∂m) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ h : Fin n → ℝ → ℝ≥0∞,
        (∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ENNReal.ofReal (p (M k)) ≤ ∏ i, h i (k i)) →
        (fun k => ENNReal.ofReal (p (G k))) ≤ᵐ[m] star m h) := by
  let μ := Measure.pi (fun _ : Fin n => m)
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  have hi : Integrable M μ := (Integrable.fin_nat_prod hg).mono' hM hbound
  obtain ⟨G, hG, hphase, hp⟩ := push hS (hm.map_sum_ac n) hi
  refine ⟨G, hG, hphase, ?_⟩
  · intro p hcont h hh
    have hiG := integrable_seminorm hG p hcont
    have hiM := integrable_seminorm hi p hcont
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hiG.1.aemeasurable) ?_
    intro s hs _
    rw [hm.setLIntegral_star h hs]
    refine le_trans ?_ (lintegral_mono_ae (ae_restrict_of_ae hh))
    have hposG : 0 ≤ᵐ[m.restrict s] (fun k => p (G k)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    have hposM : 0 ≤ᵐ[μ.restrict (S ⁻¹' s)] (fun k => p (M k)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    rw [← ofReal_integral_eq_lintegral_ofReal hiG.integrableOn hposG,
      ← ofReal_integral_eq_lintegral_ofReal hiM.integrableOn hposM]
    exact ENNReal.ofReal_le_ofReal (hp p hcont s hs)

/-- Lemma 3.1 for any frequency measure closed under addition. The same
coefficient G works simultaneously for all x and all continuous real
seminorms p. The h factors may be infinite or nonintegrable. -/
theorem FrequencyMeasure.pushforward (hm : FrequencyMeasure m)
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M : (Fin n → ℝ) → E} {g : Fin n → ℝ → ℝ}
    (hM : AEStronglyMeasurable M (Measure.pi (fun _ : Fin n => m)))
    (hg : ∀ i, Integrable (g i) m)
    (hbound : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ‖M k‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → E, Integrable G m ∧
      (∀ x : ℝ,
        (∫ k, Complex.exp (↑((∑ i, k i) * x) * Complex.I) • M k
          ∂Measure.pi (fun _ : Fin n => m)) =
        ∫ k, Complex.exp (↑(k * x) * Complex.I) • G k ∂m) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ h : Fin n → ℝ → ℝ≥0∞,
        (∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ENNReal.ofReal (p (M k)) ≤ ∏ i, h i (k i)) →
        (fun k => ENNReal.ofReal (p (G k))) ≤ᵐ[m] star m h) := by
  obtain ⟨G, hG, hphase, hdom⟩ := hm.pushforward_tests hM hg hbound
  refine ⟨G, hG, ?_, hdom⟩
  intro x
  apply hphase (fun k => Complex.exp (↑(k * x) * Complex.I))
  · fun_prop
  · intro k
    exact (Complex.norm_exp_ofReal_mul_I (k * x)).le

/-- The defining relation for the n-fold nonnegative convolution. -/
theorem FrequencyMeasure.star_spec (hm : FrequencyMeasure m)
    {n : ℕ} (h : Fin n → ℝ → ℝ≥0∞) :
    m.withDensity (star m h) =
      ((Measure.pi (fun _ : Fin n => m)).withDensity (fun k => ∏ i, h i (k i))).map
        (fun k => ∑ i, k i) := by
  ext s hs
  rw [withDensity_apply _ hs, hm.setLIntegral_star h hs, Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ (by exact (show Measurable (fun k : Fin n → ℝ => ∑ i, k i) by fun_prop) hs)]

/-- The empty convolution is the unit mass, with no continuous part. -/
theorem FrequencyMeasure.star_empty (hm : FrequencyMeasure m) (h : Fin 0 → ℝ → ℝ≥0∞) :
    m.withDensity (star m h) = Measure.dirac 0 := by
  rw [hm.star_spec]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ ((show Measurable (fun k : Fin 0 → ℝ => ∑ i, k i) by fun_prop) hs)]
  by_cases hx : (0 : ℝ) ∈ s <;> simp [hx, Measure.pi_empty_univ]

/-- Peeling off the first input recovers ordinary binary convolution of
the two weighted measures. This identifies the summed-density definition
with the iterated star in §3.1. -/
theorem FrequencyMeasure.star_cons (hm : FrequencyMeasure m)
    {n : ℕ} {h : Fin (n+1) → ℝ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    m.withDensity (star m h) =
      m.withDensity (h 0) ∗ m.withDensity (star m (fun i : Fin n => h i.succ)) := by
  let B := fun v : Fin n → ℝ => ∏ i, h i.succ (v i)
  let S := fun v : Fin n → ℝ => ∑ i, v i
  have hB : Measurable B := by unfold B; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have hB' : Measurable (fun k : Fin (n+1) → ℝ => ∏ i, h i (k i)) := by fun_prop
  have hS' : Measurable (fun k : Fin (n+1) → ℝ => ∑ i, k i) := by fun_prop
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).symm
  rw [hm.star_spec, hm.star_spec, Measure.conv]
  have he := Measure.map_prod_map (m.withDensity (h 0))
    ((Measure.pi (fun _ : Fin n => m)).withDensity B) measurable_id hS
  rw [Measure.map_id] at he
  change _ = (((m.withDensity (h 0)).prod
    (((Measure.pi (fun _ : Fin n => m)).withDensity B).map S)).map (fun z => z.1 + z.2))
  rw [he, Measure.map_map measurable_add (measurable_id.prodMap hS), prod_withDensity (hh 0) hB]
  ext s hs
  rw [Measure.map_apply hS' hs, withDensity_apply _ (hS' hs), ← e.map_eq,
    setLIntegral_map (hS' hs) hB' e.measurable]
  have hmap := measurable_add.comp (measurable_id.prodMap hS)
  rw [Measure.map_apply hmap hs, withDensity_apply _ (hmap hs)]
  simp [Function.comp_def, S, B, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.sum_univ_succ, Fin.prod_univ_succ, ← Set.preimage_comp]

/-- A density version of the binary recursion, matching the right hand
side of the Radon–Nikodym definition of the binary star. -/
theorem FrequencyMeasure.star_cons_ae (hm : FrequencyMeasure m)
    {n : ℕ} {h : Fin (n+1) → ℝ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    star m h =ᵐ[m]
      (m.withDensity (h 0) ∗ m.withDensity (star m (fun i : Fin n => h i.succ))).rnDeriv m := by
  rw [← hm.star_cons hh]
  exact (Measure.rnDeriv_withDensity m (Measure.measurable_rnDeriv _ _)).symm

/-- Lemma 3.1 for the mixed measure of §3.1. The factor bound is stated
almost everywhere, so it applies directly to representatives in L¹. -/
theorem nl_push {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M : (Fin n → ℝ) → E} {g : Fin n → ℝ → ℝ}
    (hM : AEStronglyMeasurable M (Measure.pi (fun _ : Fin n => Mixed.mixed)))
    (hg : ∀ i, Integrable (g i) Mixed.mixed)
    (hbound : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => Mixed.mixed), ‖M k‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → E, Integrable G Mixed.mixed ∧
      (∀ x : ℝ,
        (∫ k, Complex.exp (↑((∑ i, k i) * x) * Complex.I) • M k
          ∂Measure.pi (fun _ : Fin n => Mixed.mixed)) =
        ∫ k, Complex.exp (↑(k * x) * Complex.I) • G k ∂Mixed.mixed) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ h : Fin n → ℝ → ℝ≥0∞,
        (∀ᵐ k ∂Measure.pi (fun _ : Fin n => Mixed.mixed),
          ENNReal.ofReal (p (M k)) ≤ ∏ i, h i (k i)) →
        (fun k => ENNReal.ofReal (p (G k))) ≤ᵐ[Mixed.mixed] star Mixed.mixed h) :=
  mixed_frequency.pushforward hM hg hbound

section Parameters

variable {n : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The output represents the original vector-valued density on each
measurable set of frequencies. This controls the choice of representatives
on overlapping parameter intervals. -/
def Represents (m : Measure ℝ) (M : (Fin n → ℝ) → E) (G : ℝ → E) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    (∫ k in s, G k ∂m) =
      ∫ k in (fun k => ∑ i, k i) ⁻¹' s, M k ∂Measure.pi (fun _ : Fin n => m)

omit [SigmaFinite m] [CompleteSpace E] in
/-- Indicators are bounded tests. -/
theorem represents_of_tests {M : (Fin n → ℝ) → E} {G : ℝ → E}
    (h : ∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
      (∫ k, φ (∑ i, k i) • M k ∂Measure.pi (fun _ : Fin n => m)) =
        ∫ k, φ k • G k ∂m) : Represents m M G := by
  intro s hs
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  let φ := s.indicator (fun _ => (1 : ℂ))
  have hφ : Measurable φ := measurable_const.indicator hs
  have hb : ∀ k, ‖φ k‖ ≤ 1 := by
    intro k
    by_cases hk : k ∈ s <;> simp [φ, hk]
  have heq : (fun k => φ k • G k) = s.indicator G := by
    ext k
    by_cases hk : k ∈ s <;> simp [φ, hk]
  have heq' : (fun k => φ (S k) • M k) = (S ⁻¹' s).indicator M := by
    ext k
    by_cases hk : S k ∈ s <;> simp [φ, hk]
  have ht := h φ hφ hb
  change (∫ k, φ (S k) • M k ∂Measure.pi (fun _ : Fin n => m)) = _ at ht
  rw [heq', heq, integral_indicator (hS hs), integral_indicator hs] at ht
  exact ht.symm

omit [SigmaFinite m] in
/-- The choice of output commutes with continuous linear maps, including
restriction of a continuous family to a compact subinterval. -/
theorem Represents.compatible {M : (Fin n → ℝ) → E} {G : ℝ → E} {H : ℝ → F}
    (T : E →L[ℂ] F)
    (hM : Integrable M (Measure.pi (fun _ : Fin n => m)))
    (hG : Integrable G m) (hH : Integrable H m)
    (hrep : Represents m M G) (hrep' : Represents m (fun k => T (M k)) H) :
    (fun k => T (G k)) =ᵐ[m] H := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (T.integrable_comp hG) hH ?_
  intro s hs _
  rw [T.integral_comp_comm hG.integrableOn, hrep s hs, hrep' s hs,
    T.integral_comp_comm hM.integrableOn]

variable {J : Type*} [TopologicalSpace J] [CompactSpace J] [TopologicalSpace.SeparableSpace J]

omit [SigmaFinite m] [CompleteSpace E] [CompactSpace J] in
/-- A simultaneous majorant for continuous paths follows from individual
bounds at a countable dense set of times. -/
theorem simultaneous_bound {G : ℝ → C(J, E)} {p : Seminorm ℝ E} (hp : Continuous p)
    {B : ℝ → ℝ≥0∞} (hb : ∀ t : J, ∀ᵐ k ∂m, ENNReal.ofReal (p (G k t)) ≤ B k) :
    ∀ᵐ k ∂m, ∀ t, ENNReal.ofReal (p (G k t)) ≤ B k := by
  rcases isEmpty_or_nonempty J with he | he
  · exact ae_of_all _ fun _ t => isEmptyElim t
  have ht := ae_all_iff.mpr fun i : ℕ => hb (TopologicalSpace.denseSeq J i)
  filter_upwards [ht] with k hk
  have hc : IsClosed {t | ENNReal.ofReal (p (G k t)) ≤ B k} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (hp.comp (G k).continuous)) continuous_const
  intro t
  exact closure_minimal (range_subset_iff.mpr hk) hc (TopologicalSpace.denseRange_denseSeq J t)

omit [CompleteSpace E] in
/-- Multiplication by each inverse Fourier phase preserves integrability. -/
theorem integrable_phase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → E} (hM : Integrable M μ) {S : Ω → ℝ} (hS : Measurable S) (x : ℝ) :
    Integrable (fun k => Complex.exp (↑(S k * x) * Complex.I) • M k) μ := by
  let φ := fun k : Ω => Complex.exp (↑(S k * x) * Complex.I)
  have hφ : Measurable φ := by unfold φ; fun_prop
  exact hM.bdd_smul (φ := φ) 1 hφ.aestronglyMeasurable
    (ae_of_all _ fun k => (Complex.norm_exp_ofReal_mul_I (S k * x)).le)

/-- Remark 3.2 on a compact parameter set. The same frequency output
works for every parameter. The common majorant holds off one null set,
and compatibility on overlaps follows from `Represents.compatible`. -/
theorem FrequencyMeasure.parameter_push (hm : FrequencyMeasure m)
    {M : (Fin n → ℝ) → C(J, E)} {g : Fin n → ℝ → ℝ}
    (hM : AEStronglyMeasurable M (Measure.pi (fun _ : Fin n => m)))
    (hg : ∀ i, Integrable (g i) m)
    (hbound : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ‖M k‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → C(J, E), Integrable G m ∧ Represents m M G ∧
      (∀ (t : J) (x : ℝ),
        (∫ k, Complex.exp (↑((∑ i, k i) * x) * Complex.I) • M k t
          ∂Measure.pi (fun _ : Fin n => m)) =
        ∫ k, Complex.exp (↑(k * x) * Complex.I) • G k t ∂m) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ h : Fin n → ℝ → ℝ≥0∞,
        (∀ t, ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ENNReal.ofReal (p (M k t)) ≤ ∏ i, h i (k i)) →
        ∀ᵐ k ∂m, ∀ t, ENNReal.ofReal (p (G k t)) ≤ star m h k) := by
  obtain ⟨G, hG, htest, hdom⟩ := hm.pushforward_tests hM hg hbound
  refine ⟨G, hG, represents_of_tests htest, ?_, ?_⟩
  · intro t x
    let φ := fun k : ℝ => Complex.exp (↑(k * x) * Complex.I)
    have hφ : Measurable φ := by unfold φ; fun_prop
    have hb : ∀ k, ‖φ k‖ ≤ 1 := fun k => (Complex.norm_exp_ofReal_mul_I (k * x)).le
    have hi : Integrable M (Measure.pi (fun _ : Fin n => m)) :=
      (Integrable.fin_nat_prod hg).mono' hM hbound
    have hs : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
    have hi' := integrable_phase hi hs x
    have hiG := integrable_phase hG measurable_id x
    have he := congrArg (fun f : C(J, E) => f t) (htest φ hφ hb)
    dsimp only [id] at hiG
    dsimp only [φ] at he
    rw [ContinuousMap.integral_apply hi' t, ContinuousMap.integral_apply hiG t] at he
    exact he
  · intro p hp h hh
    apply simultaneous_bound hp
    intro t
    let T := ContinuousMap.evalCLM ℝ (M := E) t
    exact hdom (p.comp T.toLinearMap) (hp.comp T.continuous) h (hh t)

end Parameters


section Exhaustion

variable {n : ℕ} {E T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace T]

local instance (K : CompactExhaustion T) (i : ℕ) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (K.isCompact i)

omit [SigmaFinite m] in
/-- Compact-interval outputs glue along a countable exhaustion. The exceptional
set is independent of the parameter and of the compact piece. -/
theorem glue (K : CompactExhaustion T) (M : (Fin n → ℝ) → C(T, E))
    (G : ∀ i, ℝ → C(K i, E))
    (hi : ∀ i, Integrable (fun k => (M k).restrict (K i)) (Measure.pi (fun _ : Fin n => m)))
    (hg : ∀ i, Integrable (G i) m)
    (hr : ∀ i, Represents m (fun k => (M k).restrict (K i)) (G i)) :
    ∃ H : ℝ → C(T, E), ∀ᵐ k ∂m, ∀ i, (H k).restrict (K i) = G i k := by
  classical
  let Good := fun k : ℝ => ∀ (i j : ℕ) (t : T) (a : t ∈ K i) (b : t ∈ K j),
    G i k ⟨t, a⟩ = G j k ⟨t, b⟩
  have hgood : ∀ᵐ k ∂m, Good k := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    let l := max i j
    let U := ContinuousMap.compCLM ℂ E (ContinuousMap.inclusion (K.subset (le_max_left i j)))
    let V := ContinuousMap.compCLM ℂ E (ContinuousMap.inclusion (K.subset (le_max_right i j)))
    have hu := Represents.compatible U (hi l) (hg l) (hg i) (hr l) (hr i)
    have hv := Represents.compatible V (hi l) (hg l) (hg j) (hr l) (hr j)
    filter_upwards [hu, hv] with k hk hk'
    intro t a b
    rw [← hk, ← hk']
    rfl
  let H := fun k => if hk : Good k then
      ContinuousMap.liftCover K (fun i => G i k) hk K.exists_mem_nhds else 0
  refine ⟨H, ?_⟩
  filter_upwards [hgood] with k hk
  intro i
  rw [show H k = _ from dite_eq_left hk]
  exact ContinuousMap.liftCover_restrict

/-- The interval version of Remark 3.2. Only the restrictions to the
compact pieces need to be strongly measurable for the uniform norm.
The majorants g are integrable after taking the parameter supremum.
The exceptional set for the output bound is common to every time. -/
theorem FrequencyMeasure.parameter_exhaustion [SecondCountableTopology T]
    (hm : FrequencyMeasure m) (K : CompactExhaustion T)
    {M : (Fin n → ℝ) → C(T, E)} {g : Fin n → ℝ → ℝ}
    (hM : ∀ j, AEStronglyMeasurable (fun k => (M k).restrict (K j))
      (Measure.pi (fun _ : Fin n => m)))
    (hg : ∀ i, Integrable (g i) m)
    (hbound : ∀ j, ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m),
      ‖(M k).restrict (K j)‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → C(T, E),
      (∀ j, Integrable (fun k => (G k).restrict (K j)) m) ∧
      (∀ (t : T) (x : ℝ),
        (∫ k, Complex.exp (↑((∑ i, k i) * x) * Complex.I) • M k t
          ∂Measure.pi (fun _ : Fin n => m)) =
        ∫ k, Complex.exp (↑(k * x) * Complex.I) • G k t ∂m) ∧
      (∀ p : Seminorm ℝ E, Continuous p → ∀ h : Fin n → ℝ → ℝ≥0∞,
        (∀ t, ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ENNReal.ofReal (p (M k t)) ≤ ∏ i, h i (k i)) →
        ∀ᵐ k ∂m, ∀ t, ENNReal.ofReal (p (G k t)) ≤ star m h k) := by
  choose G hi hr hphase hdom using fun j => hm.parameter_push (hM j) hg (hbound j)
  have hint : ∀ j, Integrable (fun k => (M k).restrict (K j)) (Measure.pi (fun _ : Fin n => m)) :=
    fun j => (Integrable.fin_nat_prod hg).mono' (hM j) (hbound j)
  obtain ⟨H, hH⟩ := glue K M G hint hi hr
  refine ⟨H, ?_, ?_, ?_⟩
  · intro j
    apply (hi j).congr
    filter_upwards [hH] with k hk using (hk j).symm
  · intro t x
    obtain ⟨j, ht⟩ := K.exists_mem t
    refine (hphase j ⟨t, ht⟩ x).trans (integral_congr_ae ?_)
    filter_upwards [hH] with k hk
    rw [← hk j]
    rfl
  · intro p hp h hh
    have hlocal : ∀ᵐ k ∂m, ∀ j, ∀ t, ENNReal.ofReal (p (G j k t)) ≤ star m h k :=
      ae_all_iff.mpr fun j => hdom j p hp h (fun t => hh t)
    filter_upwards [hH, hlocal] with k hk hloc
    intro t
    obtain ⟨j, ht⟩ := K.exists_mem t
    have h' := hloc j ⟨t, ht⟩
    rw [← hk j] at h'
    exact h'

end Exhaustion


section Weights

variable {n : ℕ} {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]

/-- Weighted convolution for a finite product. The input and output
weights are nonnegative extended values. -/
theorem FrequencyMeasure.weighted_star (hm : FrequencyMeasure m)
    {f g : Fin n → ℝ → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hw : Measurable w)
    (h : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m),
      (∏ i, f i (k i)) * w (∑ i, k i) ≤ ∏ i, g i (k i)) :
    star m f * w ≤ᵐ[m] star m g := by
  have hstar : Measurable (star m f) := Measure.measurable_rnDeriv _ _
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hstar.mul hw) ?_
  intro s hs _
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  have hprod : Measurable (fun k : Fin n → ℝ => ∏ i, f i (k i)) := by fun_prop
  rw [← setLIntegral_withDensity_eq_setLIntegral_mul _ hstar hw hs, hm.star_spec,
    setLIntegral_map hs hw hS, setLIntegral_withDensity_eq_setLIntegral_mul _ hprod
      (show Measurable (fun k : Fin n → ℝ => w (∑ i, k i)) from hw.comp hS) (hS hs), hm.setLIntegral_star g hs]
  exact lintegral_mono_ae (ae_restrict_of_ae h)

/-- The analytic weight of Remark 3.2, with A equal to the reciprocal of W. -/
def radiusWeight (A R k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (A * Real.exp (R * |k|))

/-- The graph of the radius and scalar weight is separable even when
neither function is measurable. A single countable sample realizes the
supremum for every frequency and every continuous coefficient path. -/
theorem countable_weights [Nonempty T] (A R : T → ℝ) :
    ∃ d : ℕ → T, ∀ (F : C(T, ℝ)) (k : ℝ),
      (⨆ t, ENNReal.ofReal (F t) * radiusWeight (A t) (R t) k) =
      (⨆ i, ENNReal.ofReal (F (d i)) * radiusWeight (A (d i)) (R (d i)) k) := by
  let L := fun t : T => (t, A t, R t)
  let Z := range L
  let _ : Nonempty Z := ⟨⟨L (Classical.choice (inferInstance : Nonempty T)), mem_range_self _⟩⟩
  let D := TopologicalSpace.denseSeq Z
  let d := fun i => (D i).val.1
  refine ⟨d, ?_⟩
  intro F k
  let Q := fun z : Z =>
    ENNReal.ofReal (F z.val.1) * radiusWeight z.val.2.1 z.val.2.2 k
  have hc : Continuous Q := by
    unfold Q radiusWeight
    refine Continuous.ennreal_mul ?_ ?_ (fun _ => .inr ENNReal.ofReal_ne_top)
      (fun _ => .inr ENNReal.ofReal_ne_top)
    · exact ENNReal.continuous_ofReal.comp (F.continuous.comp continuous_subtypeVal.fst)
    · exact ENNReal.continuous_ofReal.comp (continuous_subtypeVal.snd.fst.mul
        (continuous_subtypeVal.snd.snd.mul continuous_const).rexp)
  let B := ⨆ i, ENNReal.ofReal (F (d i)) * radiusWeight (A (d i)) (R (d i)) k
  refine le_antisymm (iSup_le ?_) (iSup_le fun i =>
    le_iSup (fun t => ENNReal.ofReal (F t) * radiusWeight (A t) (R t) k) (d i))
  intro t
  let z : Z := ⟨L t, mem_range_self _⟩
  change Q z ≤ B
  have hs : IsClosed {z : Z | Q z ≤ B} := isClosed_le hc continuous_const
  have hD : range D ⊆ {z : Z | Q z ≤ B} := by
    apply range_subset_iff.mpr
    intro i
    have e : Q (D i) = ENNReal.ofReal (F (d i)) * radiusWeight (A (d i)) (R (d i)) k := by
      have e' : ∀ y : Z, Q y = ENNReal.ofReal (F y.val.1) *
          radiusWeight (A y.val.1) (R y.val.1) k := by
        rintro ⟨_, u, rfl⟩
        rfl
      exact e' (D i)
    exact e.le.trans (le_iSup (fun j => ENNReal.ofReal (F (d j)) *
      radiusWeight (A (d j)) (R (d j)) k) i)
  exact closure_minimal hD hs (TopologicalSpace.denseRange_denseSeq Z z)

omit [SigmaFinite m] in
/-- The common exceptional set may be chosen independently of time. -/
theorem simultaneous_weights (A R : T → ℝ) {F : ℝ → C(T, ℝ)} {B : ℝ → ℝ≥0∞}
    (h : ∀ t, ∀ᵐ k ∂m, ENNReal.ofReal (F k t) * radiusWeight (A t) (R t) k ≤ B k) :
    ∀ᵐ k ∂m, ∀ t, ENNReal.ofReal (F k t) * radiusWeight (A t) (R t) k ≤ B k := by
  rcases isEmpty_or_nonempty T with he | he
  · exact ae_of_all _ fun _ t => isEmptyElim t
  obtain ⟨d, hd⟩ := countable_weights A R
  have hc := ae_all_iff.mpr fun i => h (d i)
  filter_upwards [hc] with k hk
  intro t
  exact (le_iSup _ t).trans ((hd (F k) k).le.trans (iSup_le hk))

/-- Measurability of the frequency envelope with both weights inside
the time supremum. -/
theorem measurable_weighted_sup (A R : T → ℝ) {F : ℝ → C(T, ℝ)}
    (hF : ∀ t, Measurable (fun k => F k t)) :
    Measurable (fun k => ⨆ t, ENNReal.ofReal (F k t) * radiusWeight (A t) (R t) k) := by
  rcases isEmpty_or_nonempty T with he | he
  · simp only [iSup_of_empty]
    exact measurable_const
  obtain ⟨d, hd⟩ := countable_weights A R
  simp_rw [hd]
  refine Measurable.iSup fun i => ?_
  exact (hF (d i)).ennreal_ofReal.mul (show Measurable (radiusWeight (A (d i)) (R (d i)))
    by unfold radiusWeight; fun_prop)

/-- Supremum inside the frequency integral, with the coefficient and both
weights evaluated at the same time. -/
theorem FrequencyMeasure.weighted_sup (hm : FrequencyMeasure m)
    (A R : T → ℝ) {F : ℝ → C(T, ℝ)}
    {f : T → Fin n → ℝ → ℝ≥0∞} {g : Fin n → ℝ → ℝ≥0∞}
    (hf : ∀ t i, Measurable (f t i))
    (hF : ∀ t, (fun k => ENNReal.ofReal (F k t)) ≤ᵐ[m] star m (f t))
    (h : ∀ t, ∀ᵐ k ∂Measure.pi (fun _ : Fin n => m),
      (∏ i, f t i (k i)) * radiusWeight (A t) (R t) (∑ i, k i) ≤ ∏ i, g i (k i)) :
    ∀ᵐ k ∂m, (⨆ t, ENNReal.ofReal (F k t) * radiusWeight (A t) (R t) k) ≤ star m g k := by
  have he : ∀ t, ∀ᵐ k ∂m,
      ENNReal.ofReal (F k t) * radiusWeight (A t) (R t) k ≤ star m g k := by
    intro t
    have hw : Measurable (radiusWeight (A t) (R t)) := by unfold radiusWeight; fun_prop
    filter_upwards [hF t, hm.weighted_star (hf t) hw (h t)] with k hk hb
    exact (mul_le_mul_left hk _).trans hb
  filter_upwards [simultaneous_weights A R he] with _ hk using iSup_le hk

/-- At arity two the general definition coincides almost everywhere with
the density of the binary convolution. -/
theorem FrequencyMeasure.star_two (hm : FrequencyMeasure m)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    star m ![f, g] =ᵐ[m] (m.withDensity f ∗ m.withDensity g).rnDeriv m := by
  let h := ![f, g]
  have hh : ∀ i, Measurable (h i) := Fin.forall_fin_two.mpr ⟨hf, hg⟩
  have ht := hm.star_cons_ae hh
  rw [hm.star_cons (fun i : Fin 1 => hh i.succ), hm.star_empty, Measure.conv_dirac_zero] at ht
  exact ht

theorem radiusWeight_add {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (x y : ℝ) :
    radiusWeight A R (x+y) ≤ radiusWeight 1 R x * radiusWeight A R y := by
  unfold radiusWeight
  rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le x y) hR)) hA)

/-- The displayed weighted supremum inequality of Remark 3.2. U and V
are measurable upper bounds for the two weighted input suprema. No values
of the weights at different times are multiplied before the estimate. -/
theorem FrequencyMeasure.weighted_binary_sup (hm : FrequencyMeasure m)
    {W R : T → ℝ} (hW : ∀ t, 0 < W t) (hR : ∀ t, 0 ≤ R t)
    {F : ℝ → C(T, ℝ)} {f g : T → ℝ → ℝ≥0∞} {U V : ℝ → ℝ≥0∞}
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t, Measurable (g t))
    (hU : Measurable U) (hV : Measurable V)
    (hF : ∀ t, (fun k => ENNReal.ofReal (F k t)) ≤ᵐ[m]
      (m.withDensity (f t) ∗ m.withDensity (g t)).rnDeriv m)
    (hu : ∀ t k, f t k * radiusWeight 1 (R t) k ≤ U k)
    (hv : ∀ t k, g t k * radiusWeight (W t)⁻¹ (R t) k ≤ V k) :
    ∀ᵐ k ∂m, (⨆ t, ENNReal.ofReal (F k t) * radiusWeight (W t)⁻¹ (R t) k) ≤
      (m.withDensity U ∗ m.withDensity V).rnDeriv m k := by
  let h := fun t => ![f t, g t]
  have hh : ∀ t i, Measurable (h t i) :=
    fun t => Fin.forall_fin_two.mpr ⟨hf t, hg t⟩
  have hF' : ∀ t, (fun k => ENNReal.ofReal (F k t)) ≤ᵐ[m] star m (h t) :=
    fun t => (hF t).trans (hm.star_two (hf t) (hg t)).symm.le
  have hi : ∀ t, ∀ᵐ k ∂Measure.pi (fun _ : Fin 2 => m),
      (∏ i, h t i (k i)) * radiusWeight (W t)⁻¹ (R t) (∑ i, k i) ≤
        ∏ i, ![U, V] i (k i) := by
    intro t
    refine ae_of_all _ fun k => ?_
    rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_two]
    refine (mul_le_mul_right (radiusWeight_add (inv_pos.mpr (hW t)).le (hR t) _ _) _).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul' (hu t _) (hv t _)
  filter_upwards [hm.weighted_sup (fun t => (W t)⁻¹) R hh hF' hi, hm.star_two hU hV]
    with _ hk he using hk.trans_eq he

/-- Time envelope with the supremum evaluated at each frequency. -/
def envelope (A R : T → ℝ) (F : ℝ → C(T, ℝ)) (k : ℝ) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (F k t) * radiusWeight (A t) (R t) k

/-- Remark 3.2 with the two precise input envelopes. The left factor
uses only the analytic weight, and the right factor also uses W⁻¹. -/
theorem FrequencyMeasure.nl_param (hm : FrequencyMeasure m)
    {W R : T → ℝ} (hW : ∀ t, 0 < W t) (hR : ∀ t, 0 ≤ R t)
    {F f g : ℝ → C(T, ℝ)}
    (hf : ∀ t, Measurable (fun k => f k t)) (hg : ∀ t, Measurable (fun k => g k t))
    (hF : ∀ t, (fun k => ENNReal.ofReal (F k t)) ≤ᵐ[m]
      (m.withDensity (fun k => ENNReal.ofReal (f k t)) ∗
        m.withDensity (fun k => ENNReal.ofReal (g k t))).rnDeriv m) :
    envelope (fun t => (W t)⁻¹) R F ≤ᵐ[m]
      (m.withDensity (envelope 1 R f) ∗ m.withDensity (envelope (fun t => (W t)⁻¹) R g)).rnDeriv m :=
  hm.weighted_binary_sup hW hR
    (fun t => (hf t).ennreal_ofReal) (fun t => (hg t).ennreal_ofReal)
    (measurable_weighted_sup 1 R hf) (measurable_weighted_sup (fun t => (W t)⁻¹) R hg)
    hF (fun t k => le_iSup (fun s => ENNReal.ofReal (f k s) * radiusWeight 1 (R s) k) t)
    (fun t k => le_iSup (fun s => ENNReal.ofReal (g k s) * radiusWeight (W s)⁻¹ (R s) k) t)

end Weights
end GsqgSingular.Horizontal.Push
