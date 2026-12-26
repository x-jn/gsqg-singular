/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelBounds
public import GsqgSingular.RieszHorizontal
public import GsqgSingular.BandShear
public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# Linear graph multiplier with its frozen normalization

We first evaluate the horizontal integral, omitting only the null height
v = 0. The paired bump gives precisely the shear U. The final formula
holds for every horizontal frequency, including zero.
-/

noncomputable section
open Set Filter MeasureTheory
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {α ε B Q y : ℝ} {q u : ℝ → ℂ} {φ : ℝ → ℝ}

def source (α κ y : ℝ) (u : ℝ → ℂ) (z : Point) :=
  Riesz.wave κ z.1 * (Riesz.G α z.1 z.2 : ℂ) * u (y-z.2)

def blockDensity (α κ y : ℝ) (u : ℝ → ℂ) (t : ℝ) :=
  (Band.G (α-1) |κ| |y-t| : ℂ) * u t

def blockIntegral (α κ y : ℝ) (u : ℝ → ℂ) := ∫ t, blockDensity α κ y u t

theorem source_integrable (ha : 1 < α) (hb : α < 2) (κ y : ℝ)
    (hu : Measurable u) (huB : ∀ y, ‖u y‖ ≤ B) :
    Integrable (source α κ y u) strip := by
  have hg := potential_integrable_slab ha hb (greenConstant α) 3
  have hm : Measurable (source α κ y u) := by
    unfold source Riesz.wave Riesz.G potential
    fun_prop
  refine (hg.norm.mul_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [source, norm_mul, norm_mul, Riesz.wave_norm, one_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)

/-- The diagonal height is excluded only after integrability on the
joint strip has been checked. -/
theorem source_transform (ha : 1 < α) (hb : α < 2) (κ : ℝ)
    (hu : Measurable u) (huB : ∀ y, ‖u y‖ ≤ B) (hs : ∀ t, u t ≠ 0 → |y-t| ≤ 3) :
    Integrable (blockDensity α κ y u) ∧
      (∫ z, source α κ y u z ∂strip) = blockIntegral α κ y u := by
  let J := fun v => (Band.G (α-1) |κ| |v| : ℂ) * u (y-v)
  have hi := source_integrable ha hb κ y hu huB
  have he : (fun v => ∫ r : ℝ, source α κ y u (r,v)) =ᵐ[volume.restrict (Icc (-3:ℝ) 3)] J := by
    filter_upwards [ae_restrict_of_ae ((Set.countable_singleton (0:ℝ)).ae_notMem volume)] with v hv
    change v ≠ 0 at hv
    simp only [source, J, integral_mul_const, Riesz.horizontal ha hb κ hv]
  have hS : Function.support J ⊆ Icc (-3:ℝ) 3 := by
    intro v hv
    have hn : u (y-v) ≠ 0 := fun hz => hv (by simp [J,hz])
    exact abs_le.mp (by simpa using hs _ hn)
  have hJ : Integrable J :=
    (integrableOn_iff_integrable_of_support_subset hS).mp (hi.integral_prod_right.congr he)
  have hB : blockDensity α κ y u = fun t => J (y-t) := by
    funext t
    simp [blockDensity,J]
  refine ⟨by rw [hB]; exact hJ.comp_sub_left y, ?_⟩
  rw [integral_prod_symm _ hi, integral_congr_ae he,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ v ∉ Icc (-3:ℝ) 3, J v = 0 from fun v hv => by_contra fun hn => hv (hS hn)),
    blockIntegral, hB, integral_sub_left_eq_self]

variable {ι : Type*} [Fintype ι] [Unique ι]

/-- The scalar linear formula before specializing the signed profile. -/
theorem mode_linear (ha : 1 < α) (hb : α < 2) (ω : ℝ)
    (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (hq : Measurable q) (hQ : ∀ y, ‖q y‖ ≤ Q) (hs : ∀ t, q t ≠ 0 → |y-t| ≤ 3)
    (hm : Measurable (a default)) (hB : ∀ y, ‖a default y‖ ≤ B) :
    mode α (greenConstant α) (fun _ => 1) q ω k a y =
      -blockIntegral α 0 y q * a default y +
        blockIntegral α (ω * k default) y (fun t => q t * a default t) := by
  let b t := q t * a default t
  let κ := ω * k default
  have hb' : ∀ t, ‖b t‖ ≤ Q*B := fun t => (norm_mul _ _).trans_le
    (mul_le_mul (hQ t) (hB t) (norm_nonneg _) ((norm_nonneg _).trans (hQ t)))
  have hbs : ∀ t, b t ≠ 0 → |y-t| ≤ 3 := fun t ht =>
    hs t (fun hz => ht (by simp [b,hz]))
  have hi := source_integrable ha hb 0 y hq hQ
  have hi' := source_integrable (u := b) ha hb κ y (hq.mul hm) hb'
  have hz := (source_transform ha hb 0 hq hQ hs).2
  have hκ := (source_transform (u := b) ha hb κ (hq.mul hm) hb' hbs).2
  change _ = -blockIntegral α 0 y q * a default y + blockIntegral α κ y b
  have hin : Integrable (fun z => -source α 0 y q z * a default y) strip := hi.neg.mul_const _
  rw [← hz, ← hκ, ← integral_neg, ← integral_mul_const, ← integral_add hin hi']
  refine integral_congr_ae ?_
  filter_upwards [ae_axis 3] with z hr
  have hn : z ≠ 0 := off_axis hr z.2
  have hw : Riesz.wave κ z.1 =
      Complex.exp (Complex.I * (↑(-(ω * k default * z.1)) : ℂ)) := by
    unfold Riesz.wave κ
    congr 1
    push_cast
    ring
  simp only [modeDensity, Fintype.card_unique, Nat.sub_self, coefficient, ite_eq_right hn,
    iteratedDeriv_zero, Fintype.prod_unique, delta, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, one_mul, source, hw, Riesz.G, b]
  simp only [Riesz.wave, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  ring

theorem zero_block (q v : ℝ) : Band.G q |0| |v| = Band.base q |v| := by
  by_cases hv : v = 0 <;> simp [Band.G, Band.base, hv]

theorem bump_bound (h : Band.Bump ε φ) : ∃ M, ∀ t, ‖((φ t ^ 2 : ℝ):ℂ)‖ ≤ M := by
  obtain ⟨C,hC⟩ := (show IsCompact (Band.I ε) from isCompact_Icc).exists_bound_of_continuousOn
    (h.smooth.continuous.pow 2).continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  rw [Complex.norm_real]
  by_cases ht : φ t = 0
  · simp [ht]
  · exact (hC _ (h.support ht)).trans (le_max_left _ _)

theorem signed_support (h : Band.Bump ε φ) {t : ℝ} (ht : t ∉ domain ε) :
    GraphLevel.signedDensity φ t = 0 := by
  apply GraphLevel.signedDensity_support h
  rintro (hu|hu)
  · exact ht (Or.inr (interior_subset hu))
  · exact ht (Or.inl (interior_subset hu))

theorem signed_profile (h : Band.Bump ε φ) :
    ∃ Q, Profile (domain ε) (fun t => (GraphLevel.signedDensity φ t:ℂ)) Q := by
  obtain ⟨M,hM⟩ := bump_bound h
  refine ⟨M+M, Complex.continuous_ofReal.comp (GraphLevel.signedDensity_smooth h).continuous,
    fun t => ?_, fun t ht => by simp [signed_support h ht]⟩
  rw [GraphLevel.signedDensity, Complex.ofReal_sub]
  exact (norm_sub_le ..).trans (add_le_add (hM _) (hM _))

theorem signed_profileJet (h : Band.Bump ε φ) (m : ℕ) :
    ∃ Q, ProfileJet ε m (fun t => (GraphLevel.signedDensity φ t:ℂ)) Q := by
  refine profileJet_exists ?_ (fun t ht => by simp [signed_support h ht])
  exact Complex.ofRealCLM.contDiff.comp ((GraphLevel.signedDensity_smooth h).of_le
    (by simp))

/-- The contribution of the two signed heights is exactly the direct
minus reflected kernel that defines the frozen shear. -/
theorem shear_identity (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hw : ∀ t ∈ domain ε, |y-t| ≤ 3) :
    blockIntegral α 0 y (fun t => (GraphLevel.signedDensity φ t:ℂ)) =
      (Band.U (Band.density φ) (α-1) y:ℂ) := by
  let u := fun t => ((φ t ^ 2 : ℝ):ℂ)
  have hm : Measurable u := Complex.measurable_ofReal.comp (h.smooth.continuous.pow 2).measurable
  obtain ⟨M,hM⟩ := bump_bound h
  have h₁ (t : ℝ) (ht : u t ≠ 0) : |y-t| ≤ 3 :=
    hw _ (Or.inr (h.support (show φ t ≠ 0 from fun hz => ht (by simp [u,hz]))))
  have h₂ (t : ℝ) (ht : u (-t) ≠ 0) : |y-t| ≤ 3 := by
    have hp := abs_lt.mp ((h.active (-t)).mp (fun hz => ht (by simp [u,hz])))
    exact hw t (Or.inl ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  let F := fun t => (Band.base (α-1) |y-t|:ℂ) * u t
  let H := fun t => (Band.base (α-1) |y-t|:ℂ) * u (-t)
  have hi : Integrable F := by
    have he : blockDensity α 0 y u = F := by funext t; simp only [blockDensity,zero_block,F]
    exact he ▸ (source_transform ha hb 0 hm hM h₁).1
  have hi' : Integrable H := by
    have he : blockDensity α 0 y (fun t => u (-t)) = H := by
      funext t; simp only [blockDensity,zero_block,H]
    exact he ▸ (source_transform (u := fun t => u (-t))
      ha hb 0 (hm.comp measurable_neg) (fun t => hM (-t)) h₂).1
  have he : blockDensity α 0 y (fun t => (GraphLevel.signedDensity φ t:ℂ)) =
      fun t => F t - H t := by
    funext t
    simp only [blockDensity, zero_block, F, H, u, GraphLevel.signedDensity, Complex.ofReal_sub, mul_sub]
  rw [blockIntegral, he, integral_sub hi hi', ← integral_neg_eq_self H volume,
    ← integral_sub hi hi'.comp_neg, Band.U, Band.density,
    integral_withDensity_eq_integral_toReal_smul₀ h.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [F,H,u,sub_neg_eq_add,neg_neg,ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

/-- The multiplier (nl:linear). Its convolution term is a genuine
absolutely convergent integral, even at zero frequency. -/
theorem linear_multiplier (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) (ω : ℝ)
    (k : ι → ℝ) (a : ι → ℝ → ℂ)
    (hm : Measurable (a default)) (hB : ∀ t, ‖a default t‖ ≤ B) :
    let p := fun t => (GraphLevel.signedDensity φ t:ℂ)
    let b := fun t => p t * a default t
    Integrable (blockDensity α (ω * k default) y b) ∧
      mode α (greenConstant α) (fun _ => 1) p ω k a y =
        -(Band.U (Band.density φ) (α-1) y:ℂ) * a default y +
          blockIntegral α (ω * k default) y b := by
  intro p b
  have hw : ∀ t ∈ domain ε, |y-t| ≤ 3 := by
    intro t ht
    rcases hy with hy|hy <;> rcases ht with ht|ht <;>
      exact abs_le.mpr ⟨by linarith [hy.1,ht.2], by linarith [hy.2,ht.1]⟩
  obtain ⟨M,hp⟩ := signed_profile h
  have hs (t : ℝ) (ht : p t ≠ 0) : |y-t| ≤ 3 := hw t (by_contra fun hn => ht (hp.support _ hn))
  have hab (t : ℝ) : ‖b t‖ ≤ M*B := (norm_mul _ _).trans_le
    (mul_le_mul (hp.bound t) (hB t) (norm_nonneg _) hp.nonneg)
  have hbs (t : ℝ) (ht : b t ≠ 0) : |y-t| ≤ 3 :=
    hs t (fun hz => ht (by simp [b,hz]))
  refine ⟨(source_transform ha hb _ (hp.continuous.measurable.mul hm) hab hbs).1, ?_⟩
  rw [mode_linear ha hb ω k a hp.continuous.measurable hp.bound hs hm hB,
    shear_identity ha hb h hw]

end GsqgSingular.GraphKernel
