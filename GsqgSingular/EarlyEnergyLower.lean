/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyKernel

@[expose] public section

/-!
# The lower order weighted convolution bound

Pair each translated input with a fixed test and differentiate in the
translation parameter. This gives the L² translation bound without a
pointwise choice of intermediate points. The splitting radius can be
chosen independently for every time slice.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.EarlyEnergy
attribute [local instance] planeHaar
open GlobalEnergy (axis step)
open PV (radius norm_le_radius radius_nonneg)
open PV.Convolution (Bound modulus envelope)

variable {k f g Ω : Field} {A C D h d H : ℝ}

theorem test_step (hf : Test f) (hd : ContDiff ℝ 1 f) (i : Bool) :
    Test (step 1 i f) :=
  ⟨(hd.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    (hf.compact.fderiv ℝ).comp_left (g := fun L : Point →L[ℝ] ℝ => L ((1:ℝ) • axis i)) rfl⟩

theorem Test.bound (hf : Test f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := hf.compact.isCompact.exists_bound_of_continuousOn hf.cont.continuousOn
  refine ⟨|B|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx, abs_zero]
    exact abs_nonneg _
  exact (hB x (subset_tsupport f hx)).trans (le_abs_self _)

def cross (g f : Field) (z : Point) := ∫ x, g x * f (x-z)

theorem cross_abs (hg : Test g) (hf : Test f) (z : Point) :
    |cross g f z| ≤ norm₂ g * norm₂ f := by
  rw [cross, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs, abs_mul] using translated_cauchy hg hf z

theorem cross_deriv (hg : Test g) (hf : Test f) (hd : ContDiff ℝ 1 f)
    (z : Point) (s : ℝ) :
    HasDerivAt (fun t : ℝ => cross g f (t • z))
      ((-z.1) * cross g (step 1 false f) (s • z) +
       (-z.2) * cross g (step 1 true f) (s • z)) s := by
  let L := fun x => fderiv ℝ f x (-z)
  have hL : Test L :=
    ⟨(hd.continuous_fderiv one_ne_zero).clm_apply continuous_const,
     (hf.compact.fderiv ℝ).comp_left (g := fun D : Point →L[ℝ] ℝ => D (-z)) rfl⟩
  obtain ⟨B,_,hB⟩ := hL.bound
  let F := fun (t : ℝ) (x : Point) => g x * f (x - t • z)
  let G := fun (t : ℝ) (x : Point) => g x * L (x - t • z)
  have hs (t : ℝ) : Continuous (fun x : Point => x - t • z) :=
    continuous_id.sub continuous_const
  have hF (t : ℝ) : Integrable (F t) := hg.int_mul (hf.cont.comp (hs t))
  have hG : Integrable (G s) := hg.int_mul (hL.cont.comp (hs s))
  have hh : HasDerivAt (fun t => ∫ x, F t x) (∫ x, G s x) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun x => |g x| * B)
      (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
      (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
      (hF s) hG.aestronglyMeasurable ?_ (hg.abs.integrable.mul_const B) ?_).2
    · filter_upwards with x t _
      simp only [G, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    · filter_upwards with x t _
      have ht : HasDerivAt (fun u : ℝ => x - u • z) (-z) t := by
        simpa using (((hasDerivAt_id' t).smul_const z).const_sub x)
      exact (((hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht).const_mul (g x))
  refine hh.congr_deriv ?_
  have hi (i : Bool) : Integrable (fun x => g x * step 1 i f (x-s • z)) :=
    hg.int_mul ((test_step hf hd i).cont.comp (hs s))
  rw [cross, cross, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi false).const_mul (-z.1)) ((hi true).const_mul (-z.2))]
  congr 1
  funext x
  simp only [G, L, GlobalEnergy.step_apply, one_mul, axis,
    EnergyUnique.gradient_components (fderiv ℝ f _) (-z), Prod.fst_neg, Prod.snd_neg]
  ring


theorem cross_modulus (hg : Test g) (hf : Test f) (hd : ContDiff ℝ 1 f)
    (hh : 0 < h) (_hA : 0 ≤ A) (h₀ : norm₂ f ≤ A)
    (h₁ : ∀ i, h * norm₂ (step 1 i f) ≤ A) (z : Point) :
    |cross g f z - cross g f 0| ≤ modulus h z * (2 * norm₂ g * A) := by
  have hgn := norm₂_nonneg g
  rcases le_total 1 (radius z / h) with hz|hz
  · rw [modulus, min_eq_right hz, one_mul]
    refine ((abs_sub _ _).trans (add_le_add (cross_abs hg hf z) (cross_abs hg hf 0))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₀ hgn]
  rw [modulus, min_eq_left hz]
  let B := radius z * (norm₂ g * (A/h))
  have hb (i : Bool) (t : ℝ) (u : ℝ) (hu : |u| ≤ ‖z‖) :
      ‖u * cross g (step 1 i f) (t • z)‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hu.trans (norm_le_radius z)) ((cross_abs hg (test_step hf hd i) _).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mpr
        ((mul_comm _ h).trans_le (h₁ i))) hgn)) (abs_nonneg _) (radius_nonneg z)
  have hu := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (_ : t ∈ Icc (0:ℝ) 1) => (cross_deriv hg hf hd z t).hasDerivWithinAt)
    (fun t (_ : t ∈ Ico (0:ℝ) 1) => (norm_add_le _ _).trans
      (add_le_add (hb false t (-z.1) (by rw [abs_neg]; simpa only [Real.norm_eq_abs] using norm_fst_le z))
        (hb true t (-z.2) (by rw [abs_neg]; simpa only [Real.norm_eq_abs] using norm_snd_le z))))
    1 (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, zero_smul, sub_zero, mul_one, Real.norm_eq_abs] at hu
  exact hu.trans_eq (by unfold B; ring)

theorem odd_integral (ho : ∀ z, k (-z) = -k z) : (∫ z, k z) = 0 := by
  have h := integral_neg_eq_self k volume
  simp_rw [ho] at h
  rw [integral_neg] at h
  linarith

theorem act_norm (hk : Test k) (hh : 0 < h) (hK : Bound k h C)
    (hf : Test f) (hd : ContDiff ℝ 1 f) (hA : 0 ≤ A) (h₀ : norm₂ f ≤ A)
    (h₁ : ∀ i, h * norm₂ (step 1 i f) ≤ A) :
    norm₂ (act k f) ≤ 2 * C * A := by
  have hC := hK.nonneg hh
  refine norm₂_of_dual (hk.act hf) (by positivity) ?_
  intro g hg
  have he : pair g (act k f) = ∫ z, k z * (cross g f z - cross g f 0) := by
    simp only [mul_sub, cross]
    rw [integral_sub (action_pair_integrable hk hg hf)
      (hk.integrable.mul_const _), integral_mul_const, odd_integral hK.odd,
      zero_mul, sub_zero, action_pair_swap hk hg hf.cont]
  have hn := norm₂_nonneg g
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.mul_const (2 * norm₂ g * A))
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, envelope, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cross_modulus hg hf hd hh hA h₀ h₁ z) (abs_nonneg _)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hK.mass (by positivity : 0 ≤ 2 * norm₂ g * A)).trans_eq
    (by ring)

/-- The weighted lower-order estimate with the free derivative paid
at scale h. In the application h is 1/(N_* π_*). -/
theorem weighted_lower (hk : Test k) (hh : 0 < h) (hK : Bound k h C)
    (hD : Bound k d D) (hs : ∀ z, k z ≠ 0 → ‖z‖ ≤ d)
    (hw : Weight Ω d H) (hf : Test f) (hd : ContDiff ℝ 1 (Ω*f))
    (hA : 0 ≤ A) (h₀ : norm₂ (Ω*f) ≤ A)
    (h₁ : ∀ i, h * norm₂ (step 1 i (Ω*f)) ≤ A) :
    norm₂ (Ω * act k f) ≤ (D * H + 2 * C) * A := by
  have h0 := hw.nonneg
  have hD0 := hD.nonneg (zero_lt_one.trans_le hw.scale)
  have hF := hf.left hw.cont
  have h₂ := weighted_comm hk hD hs hw hf
  have h₃ := act_norm hk hh hK hF hd hA h₀ h₁
  have hh' := norm₂_add_le (hk.comm hw.cont hf) (hk.act hF)
  rw [comm, sub_add_cancel] at hh'
  exact (hh'.trans (add_le_add (h₂.trans (mul_le_mul_of_nonneg_left h₀
    (mul_nonneg hD0 h0))) h₃)).trans_eq (by ring)

end GsqgSingular.EarlyEnergy
