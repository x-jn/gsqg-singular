/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Schur.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   A single free input and a common integrable singularity for all degrees. -/
module

public import GsqgSingular.GraphKernelMode

@[expose] public section

/-!
# Weighted free-input estimates

The coefficient has one factor of the profile at the second height.
The weight at the evaluation height therefore transfers to either
argument of the free difference. Translation in the second coordinate
preserves horizontal strip mass.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real

namespace GsqgSingular.GraphKernel
section Energy

variable {w : Point → ℝ} {f : ℝ → ℝ}

/-- Integrating the shifted term in Schur's estimate gives the same
mass as integrating the unshifted term, even on the unbounded strip. -/
theorem translated_mass (hw : Integrable w strip) (hwm : Measurable w)
    (hf : Integrable f volume) (hfm : Measurable f) :
    let H := fun p : ℝ × Point => w p.2 * f (p.1-p.2.2)
    Integrable H ((volume : Measure ℝ).prod strip) ∧
      (∫ p, H p ∂(volume : Measure ℝ).prod strip) =
        (∫ z, w z ∂strip) * ∫ y, f y := by
  let H := fun p : ℝ × Point => w p.2 * f (p.1-p.2.2)
  have hm : Measurable H := by unfold H; fun_prop
  have hi : Integrable H ((volume : Measure ℝ).prod strip) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z => (hf.comp_sub_right z.2).const_mul (w z)
    · have he (z : Point) : (∫ y, ‖H (y,z)‖) = ‖w z‖ * ∫ t, ‖f t‖ := by
        simp only [H, norm_mul]
        rw [integral_const_mul, integral_sub_right_eq_self (fun t => ‖f t‖)]
      simp_rw [he]
      exact hw.norm.mul_const _
  refine ⟨hi, ?_⟩
  change (∫ p, H p ∂(volume : Measure ℝ).prod strip) = _
  rw [integral_prod_symm H hi]
  simp only [H]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  rw [integral_mul_const]

/-- The nonnegative comparator for the weighted norm squared for
`nl:free`. -/
def squareEnvelope (w : Point → ℝ) (f : ℝ → ℝ) (p : ℝ × Point) : ℝ :=
  w p.2 * f p.1 ^ 2 + w p.2 * f (p.1-p.2.2) ^ 2

theorem square_mass (hw : Integrable w strip) (hwm : Measurable w)
    (hf : Integrable (fun t => f t ^ 2) volume) (hfm : Measurable f) :
    Integrable (squareEnvelope w f) ((volume : Measure ℝ).prod strip) ∧
      (∫ p, squareEnvelope w f p ∂(volume : Measure ℝ).prod strip) =
        2 * (∫ z, w z ∂strip) * ∫ y, f y ^ 2 := by
  obtain ⟨ht,he⟩ := translated_mass hw hwm hf (hfm.pow_const 2)
  have hu : Integrable (fun p : ℝ × Point => w p.2 * f p.1 ^ 2)
      ((volume : Measure ℝ).prod strip) := (hw.mul_prod hf).swap
  refine ⟨hu.add ht, ?_⟩
  unfold squareEnvelope
  rw [integral_add hu ht, he, integral_prod_symm _ hu]
  simp_rw [integral_const_mul, integral_mul_const]
  ring

/-- The pointwise step of Schur's test. The proof uses only the
arithmetic-geometric mean inequality and the mass of the convolution
kernel. -/
theorem square_bound (hw : Integrable w strip) (hwn : ∀ z, 0 ≤ w z)
    {F : Point → ℂ} {y : ℝ} (hFi : Integrable F strip)
    (hi : Integrable (fun z => squareEnvelope w f (y,z)) strip)
    (hF : ∀ᵐ z ∂strip, ‖F z‖ ≤ w z * (f y + f (y-z.2))) :
    ‖∫ z, F z ∂strip‖ ^ 2 ≤
      2 * (∫ z, w z ∂strip) * ∫ z, squareEnvelope w f (y,z) ∂strip := by
  let A := ∫ z, w z ∂strip
  let a := ‖∫ z, F z ∂strip‖
  let D := ∫ z, squareEnvelope w f (y,z) ∂strip
  have hA : 0 ≤ A := integral_nonneg hwn
  have ha : 0 ≤ a := norm_nonneg _
  rcases hA.eq_or_lt with hz|hp
  · have he := (integral_eq_zero_iff_of_nonneg hwn hw).mp hz.symm
    have hf : F =ᵐ[strip] 0 := by
      filter_upwards [hF, he] with z hf he
      simp only [he, Pi.zero_apply, zero_mul, norm_le_zero_iff] at hf
      exact hf
    dsimp only [A] at hz
    rw [integral_congr_ae hf, integral_zero', ← hz]
    simp
  have haux : 2*A*a*a ≤ a^2 * A + 2*A^2 * D := by
    calc
      _ = ‖∫ z, (2*A*a) • F z ∂strip‖ := by
        rw [integral_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*A*a)]
      _ ≤ ∫ z, (a^2 * w z + 2*A^2 * squareEnvelope w f (y,z)) ∂strip := by
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae (hFi.smul (2*A*a)).norm ((hw.const_mul _).add (hi.const_mul _)) ?_)
        filter_upwards [hF] with z hz
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*A*a)]
        refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*A*a)).trans ?_
        have hsq : 2*A*a*(f y + f (y-z.2)) ≤ a^2 + 2*A^2 * (f y ^ 2 + f (y-z.2) ^ 2) := by
          nlinarith [sq_nonneg (a - A*(f y + f (y-z.2))), sq_nonneg (A*(f y - f (y-z.2)))]
        unfold squareEnvelope
        linarith [mul_le_mul_of_nonneg_left hsq (hwn z)]
      _ = _ := by
        rw [integral_add (hw.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  change a^2 ≤ 2 * A * D
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

/-- Schur's test for the two terms appearing in the energy estimate of
`nl:free`. The integration in `y` may be restricted to a measurable
profile by extending the output by zero. -/
theorem schur (hw : Integrable w strip) (hwm : Measurable w) (hwn : ∀ z, 0 ≤ w z)
    (hf : Integrable (fun t => f t ^ 2) volume) (hfm : Measurable f)
    {g : ℝ → ℂ} (hg : Measurable g) {F : ℝ → Point → ℂ}
    (hFi : ∀ y, Integrable (F y) strip)
    (he : ∀ y, g y = ∫ z, F y z ∂strip)
    (hF : ∀ y, ∀ᵐ z ∂strip, ‖F y z‖ ≤ w z * (f y + f (y-z.2))) :
    Integrable (fun y => ‖g y‖^2) volume ∧
      (∫ y, ‖g y‖^2) ≤ 4 * (∫ z, w z ∂strip)^2 * ∫ y, f y ^ 2 := by
  obtain ⟨hi,hm⟩ := square_mass hw hwm hf hfm
  let B (y : ℝ) := 2 * (∫ z, w z ∂strip) * ∫ z, squareEnvelope w f (y,z) ∂strip
  have hb : Integrable B volume := hi.integral_prod_left.const_mul _
  have hle : ∀ᵐ y ∂volume, ‖g y‖^2 ≤ B y := by
    filter_upwards [hi.prod_right_ae] with y hy
    rw [he y]
    exact square_bound hw hwn (hFi y) hy (hF y)
  have hgi : Integrable (fun y => ‖g y‖^2) volume := by
    refine hb.mono' ((hg.norm.pow_const 2).aestronglyMeasurable) ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle
  refine ⟨hgi, (integral_mono_ae hgi hb hle).trans_eq ?_⟩
  unfold B
  rw [integral_const_mul, ← integral_prod _ hi, hm]
  ring

end Energy

variable {φ : ℝ → ℝ} {P Q C : ℝ} {q : ℝ → ℂ} {E : Set ℝ}

/-- Move the profile weight onto the one energy input. -/
theorem move_weight (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P)
    (hQ : 0 ≤ Q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (u v : ℝ) :
    φ u * ‖q v‖ * (x+x') ≤ Q * P * (φ u * x + φ v * x') := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq v) (hp u))
    (add_nonneg hx hx')).trans ?_
  have hu := hp u
  have hv := hp v
  have h₁ := mul_le_mul_of_nonneg_left (hp' v) (by positivity : 0 ≤ Q * φ u * x)
  have h₂ := mul_le_mul_of_nonneg_left (hp' u) (by positivity : 0 ≤ Q * φ v * x')
  linarith only [h₁, h₂]

theorem weighted_integrable (hE : IsCompact E)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hpm : Measurable φ) {u : ℝ → ℂ} (hm : Measurable u)
    {B : ℝ} (hg : ∀ t ∈ E, ‖u t‖ ≤ B) :
    Integrable (fun t => (φ t * ‖u t‖)^2) volume := by
  have he : IntegrableOn (fun t => (φ t * ‖u t‖)^2) E volume := by
    refine IntegrableOn.of_bound hE.measure_lt_top (by fun_prop) ((P*B)^2) ?_
    filter_upwards [ae_restrict_mem hE.measurableSet] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht' := hp t
    have hB := (norm_nonneg _).trans (hg t ht)
    have hP := ht'.trans (hp' t)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hp' t) (hg t ht)
      (norm_nonneg _) hP) 2
  refine (he.integrable_indicator hE.measurableSet).congr (Eventually.of_forall fun t => ?_)
  by_cases h : t ∈ E
  · rw [indicator_of_mem h]
  · simp [indicator_of_notMem h, hs t h]

theorem coefficient_joint {q : ℝ → ℂ} (m : ℕ) (α c : ℝ) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hq : Continuous q) :
    Measurable (Function.uncurry (coefficient m α c χ q)) := by
  have hm : Measurable (fun z : Point =>
      χ z.1 * iteratedDeriv m (potential α c z.1) z.2) :=
    (hχ.comp measurable_fst).mul (derivative_measurable α c m)
  have hs : MeasurableSet {p : ℝ × Point | p.2 = 0} :=
    measurable_snd (measurableSet_singleton (0 : Point))
  unfold Function.uncurry coefficient
  apply Measurable.ite hs measurable_const
  exact ((hq.measurable.comp (f := fun p : ℝ × Point => p.1-p.2.2) (by fun_prop)).mul
    (Complex.measurable_ofReal.comp (hm.comp measurable_snd))).neg.div_const _

/-- Weighted norm from (nl:free) with the global zero extension of q. -/
def tau (q u : ℝ → ℂ) : ℝ := √(∫ y, (√‖q y‖ * ‖u y‖)^2)

theorem tau_eq_on (hq : Profile E q Q) (u : ℝ → ℂ) :
    tau q u = √(∫ y in E, ‖q y‖ * ‖u y‖^2) := by
  unfold tau
  simp_rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by simp [hq.support t ht])]

/-- A pointwise estimate retaining the profile and free difference yields
a weighted estimate. The integral of K need only describe M on E. -/
theorem tau_estimate {w : Point → ℝ} (hw : Integrable w strip)
    (hwm : Measurable w) (hwn : ∀ z, 0 ≤ w z)
    (hE : IsCompact E) (hq : Profile E q Q) {u M : ℝ → ℂ}
    (hu : Measurable u) {B : ℝ} (hub : ∀ y ∈ E, ‖u y‖ ≤ B)
    (hM : Measurable M) {K : ℝ → Point → ℂ} (hK : ∀ y ∈ E, Integrable (K y) strip)
    (he : ∀ y ∈ E, M y = ∫ z, K y z ∂strip)
    (hC : 0 ≤ C)
    (hb : ∀ y ∈ E, ∀ᵐ z ∂strip,
      ‖K y z‖ ≤ C * (‖q (y-z.2)‖ * (‖u y‖ + ‖u (y-z.2)‖) * w z)) :
    Integrable (fun y => (√‖q y‖ * ‖M y‖)^2) ∧
      tau q M ≤ 2*C*Q*(∫ z, w z ∂strip)*tau q u := by
  let φ := fun y => √‖q y‖
  let F (y : ℝ) (z : Point) := (φ y : ℂ) * K y z
  let G (y : ℝ) := (φ y : ℂ) * M y
  have hQ := hq.nonneg
  have hp : ∀ y, 0 ≤ φ y := fun _ => Real.sqrt_nonneg _
  have hp' : ∀ y, φ y ≤ √Q := fun y => Real.sqrt_le_sqrt (hq.bound y)
  have hs : ∀ y ∉ E, φ y = 0 := fun y hy => by simp [φ, hq.support y hy]
  have hpm : Measurable φ := hq.continuous.norm.sqrt.measurable
  have hφ (y : ℝ) : ‖q y‖ ≤ √Q * φ y := by
    calc
      _ = φ y * φ y := (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp' y) (hp y)
  have hG : Measurable G := (Complex.measurable_ofReal.comp hpm).mul hM
  have hFi (y : ℝ) : Integrable (F y) strip := by
    by_cases hy : y ∈ E
    · exact (hK y hy).const_mul _
    · simp [F, hs y hy]
  have hGe (y : ℝ) : G y = ∫ z, F y z ∂strip := by
    by_cases hy : y ∈ E
    · simp only [F, G, he y hy, integral_const_mul]
    · simp [F, G, hs y hy]
  have hF (y : ℝ) : ∀ᵐ z ∂strip, ‖F y z‖ ≤ C*Q*w z *
      (φ y * ‖u y‖ + φ (y-z.2) * ‖u (y-z.2)‖) := by
    by_cases hy : y ∈ E
    · filter_upwards [hb y hy] with z hz
      have hm := move_weight hp hp' (Real.sqrt_nonneg Q) hφ
        (norm_nonneg (u y)) (norm_nonneg (u (y-z.2))) y (y-z.2)
      rw [Real.mul_self_sqrt hQ] at hm
      rw [show F y z = (φ y : ℂ) * K y z from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hp y)]
      calc
        _ ≤ φ y * (C * (‖q (y-z.2)‖ * (‖u y‖ + ‖u (y-z.2)‖) * w z)) :=
          mul_le_mul_of_nonneg_left hz (hp y)
        _ = C*w z * (φ y * ‖q (y-z.2)‖ * (‖u y‖ + ‖u (y-z.2)‖)) := by ring
        _ ≤ C*w z * (Q * (φ y * ‖u y‖ + φ (y-z.2) * ‖u (y-z.2)‖)) :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg hC (hwn z))
        _ = _ := by ring
    · refine Eventually.of_forall fun z => ?_
      have hwz := hwn z
      have hpy := hp (y-z.2)
      simp only [F, hs y hy, Complex.ofReal_zero, zero_mul, norm_zero, zero_add]
      positivity
  obtain ⟨hi,hle⟩ := schur (hw.const_mul (C*Q)) (measurable_const.mul hwm)
    (fun z => mul_nonneg (by positivity) (hwn z))
    (weighted_integrable hE hp hp' hs hpm hu hub) (hpm.mul hu.norm) hG hFi hGe hF
  have hn (y : ℝ) : ‖G y‖ = φ y * ‖M y‖ := by
    rw [show G y = (φ y : ℂ)*M y from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hp y)]
  simp_rw [hn] at hi hle
  rw [integral_const_mul] at hle
  refine ⟨hi, (Real.sqrt_le_sqrt hle).trans_eq ?_⟩
  have hw' : 0 ≤ ∫ z, w z ∂strip := integral_nonneg hwn
  rw [show 4 * (C*Q*(∫ z, w z ∂strip))^2 = (2*C*Q*(∫ z, w z ∂strip))^2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rfl

variable {ι : Type*} [Fintype ι] {i : ι} {α c ω W : ℝ} {χ : ℝ → ℝ} {k A : ι → ℝ}
  {a : ι → ℝ → ℂ}

theorem mode_measurable (α c ω : ℝ) (k : ι → ℝ)
    (hχ : Measurable χ) (hq : Continuous q) (ha : ∀ i, Measurable (a i)) :
    Measurable (mode α c χ q ω k a) := by
  unfold mode
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  apply (coefficient_joint _ α c hχ hq).mul
  apply Finset.measurable_prod
  intro j _
  have h₁ : Measurable (fun p : ℝ × Point => a j (p.1-p.2.2)) :=
    (ha j).comp (f := fun p : ℝ × Point => p.1-p.2.2) (by fun_prop)
  exact ((ha j).comp measurable_fst).sub (Measurable.mul (by fun_prop) h₁)

variable [DecidableEq ι]

/-- The bound is uniform on the entire strip. A weight w may instead
majorize the kernel only where the horizontal multiplier is nonzero. -/
theorem mode_tau_of_majorant (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) (hE : IsCompact E)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    {B : ℝ} (hi : ∀ y ∈ E, ‖a i y‖ ≤ B)
    {w : Point → ℝ} (hw : Integrable w strip) (hwm : Measurable w)
    (hwn : ∀ z, 0 ≤ w z) (hmajor : ∀ z, χ z.1 ≠ 0 → majorant α z ≤ w z) :
    let M := mode α c χ q ω k a
    Integrable (fun y => (√‖q y‖ * ‖M y‖)^2) ∧
      tau q M ≤ c*Q*8^Fintype.card ι*(∏ j ∈ Finset.univ.erase i, A j)*
        (∫ z, w z ∂strip)*tau q (a i) := by
  intro M
  let C := 4*c*8^(Fintype.card ι - 1)*(∏ j ∈ Finset.univ.erase i, A j)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => h.nonneg j)
  have hn := Nat.sub_add_cancel (Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩))
  have he : c*Q*8^Fintype.card ι*(∏ j ∈ Finset.univ.erase i, A j) = 2*C*Q := by
    have he : (8:ℝ)^Fintype.card ι = 8^(Fintype.card ι - 1) * 8 :=
      (congrArg ((8:ℝ) ^ ·) hn.symm).trans (pow_succ _ _)
    unfold C
    rw [he]
    ring
  rw [he]
  refine tau_estimate hw hwm hwn hE hq (h.measurable i) hi
    (mode_measurable α c ω k hχ hq.continuous h.measurable)
    (fun _ hy => modeDensity_integrable ha hb hc hχ hχb hq h hy)
    (fun _ _ => rfl) hC fun y hy => Eventually.of_forall fun z => ?_
  have hwz := hwn z
  by_cases hz : y-z.2 ∈ E
  · by_cases ht : χ z.1 = 0
    · simp only [modeDensity, coefficient, ht, zero_mul, Complex.ofReal_zero, mul_zero,
        neg_zero, zero_div, ite_self, norm_zero]
      positivity
    · refine (single_input_bound ha hb hc hχb q i z h.nonneg
        (fun j hj => h.rest j hj y hy z hz)).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (delta_le ..) (norm_nonneg _)) (hmajor z ht)
        (majorant_nonneg α z) (by positivity)) hC
  · rw [modeDensity, hq.coefficient_zero _ _ _ _ hz, zero_mul, norm_zero]
    positivity

theorem mode_tau (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) (hE : IsCompact E)
    (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    {B : ℝ} (hi : ∀ y ∈ E, ‖a i y‖ ≤ B) :
    let M := mode α c χ q ω k a
    Integrable (fun y => (√‖q y‖ * ‖M y‖)^2) ∧
      tau q M ≤ c*Q*8^Fintype.card ι*(∏ j ∈ Finset.univ.erase i, A j)*
        (∫ z, majorant α z ∂strip)*tau q (a i) :=
  mode_tau_of_majorant ha hb hc hχ hχb hE hq h hi (majorant_integrable ha hb 3)
    (majorant_measurable α) (majorant_nonneg α) (fun _ _ => le_rfl)

/-- The cutoff error gains the power R^(1−α) in the weighted norm. -/
theorem mode_cutoff_tau (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψb : ∀ r, ψ r ∈ Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → ψ r = 1)
    (hE : IsCompact E) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    {B : ℝ} (hi : ∀ y ∈ E, ‖a i y‖ ≤ B) :
    tau q (fun y => mode α c ψ q ω k a y - mode α c (fun _ => 1) q ω k a y) ≤
      c*Q*8^Fintype.card ι*(∏ j ∈ Finset.univ.erase i, A j)*(6*tailMass α R)*tau q (a i) := by
  have hψ' : ∀ r, |ψ r| ≤ 1 := fun r => by rw [abs_of_nonneg (hψb r).1]; exact (hψb r).2
  have hη : ∀ r, |ψ r - 1| ≤ 1 := fun r => abs_le.mpr
    ⟨by linarith [(hψb r).1], by linarith [(hψb r).2]⟩
  have ht : Integrable (fun z : Point => tail α R z.1) strip := (tail_mass ha hR).1.comp_fst _
  have hmajor (z : Point) (hz : ψ z.1 - 1 ≠ 0) : majorant α z ≤ tail α R z.1 :=
    majorant_le_tail ha hR ((not_le.mp (fun hle => hz (sub_eq_zero.mpr
      (hsame z.1 hle)))).le.trans (abs_first_le_radius ..))
  have hh := (mode_tau_of_majorant ha hb hc (hψ.sub measurable_const) hη hE hq h hi ht
    (by unfold tail; fun_prop) (fun z => Real.rpow_nonneg (le_max_of_le_left hR.le) _)
    hmajor).2
  rw [integral_tail ha hR] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [tau_eq_on hq, tau_eq_on hq]
  congr 1
  refine setIntegral_congr_fun hE.measurableSet fun y hy => ?_
  rw [mode_sub ha hb hc hψ hψ' measurable_const (by simp) hq h hy]
  rfl

end GsqgSingular.GraphKernel
