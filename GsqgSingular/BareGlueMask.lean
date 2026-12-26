/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueEllipse
public import GsqgSingular.EarlyEnergyTerms

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Derivatives and uniform size of a moving cutoff
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue

variable {D d t B b G s χ W H : ℝ} {n i : ℕ} {x y v : Point}

open EarlyEnergy (Cb)
open GlobalEnergy (axis step)

theorem bound_transition : ∃ K : ℝ, 1 ≤ K ∧ ∀ x, |deriv smoothTransition x| ≤ K := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_deriv le_rfl).continuousOn
  refine ⟨max 1 K,le_max_left _ _,fun x => ?_⟩
  rcases le_or_gt x 0 with hx|hx
  · have hm : IsLocalMin smoothTransition x :=
      Filter.Eventually.of_forall fun y => (smoothTransition.zero_of_nonpos hx).trans_le
        (smoothTransition.nonneg y)
    rw [hm.deriv_eq_zero,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt 1 x with h₁|h₁
  · have hm : IsLocalMax smoothTransition x :=
      Filter.Eventually.of_forall fun y => (smoothTransition.le_one y).trans_eq
        (smoothTransition.one_of_one_le h₁).symm
    rw [hm.deriv_eq_zero,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact (hK x ⟨hx.le,h₁.le⟩).trans (le_max_right _ _)

def rampCost := bound_transition.choose

theorem rampCost_one : 1 ≤ rampCost := bound_transition.choose_spec.1

def spatialRate (t B : ℝ) (x v : Point) :=
  2*(x.1/B)*(v.1/B) + (1+t)*(2*x.2*v.2)

def timeRate (B b : ℝ) (x : Point) :=
  -(2*(x.1/B)^2*(b/B)) + x.2^2

def maskRate (D : ℝ) (n i : ℕ) (t B b : ℝ) : Field :=
  fun x => -deriv smoothTransition (level D n i t B x) *
    (frequency D n * timeRate B b x)


theorem mask_smooth (D : ℝ) (n i : ℕ) (t B : ℝ) :
    ContDiff ℝ ∞ (mask D n i t B) := by
  have hq : ContDiff ℝ ∞ (quadratic t B) :=
    ((contDiff_fst.div_const B).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hl : ContDiff ℝ ∞ (level D n i t B) :=
    (contDiff_const.mul (hq.sub contDiff_const)).add contDiff_const
  exact contDiff_const.sub (smoothTransition.contDiff.comp hl)

theorem mask_derivative (D : ℝ) (n i : ℕ) (t B : ℝ) (x v : Point) :
    fderiv ℝ (mask D n i t B) x v =
      -deriv smoothTransition (level D n i t B x) *
        (frequency D n * spatialRate t B x v) := by
  let p := fun r : ℝ => x + r • v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h₀ : p 0 = x := by simp [p]
  have h : HasDerivAt (mask D n i t B ∘ p) (fderiv ℝ (mask D n i t B) x v) 0 := by
    have h' := (((mask_smooth D n i t B).differentiable (by simp)) (p 0)).hasFDerivAt
      |>.comp_hasDerivAt 0 hp
    rwa [h₀] at h'
  have h₁ : HasDerivAt (fun r => (p r).1) v.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p 0)).comp_hasDerivAt 0 hp
  have h₂ : HasDerivAt (fun r => (p r).2) v.2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p 0)).comp_hasDerivAt 0 hp
  have hq : HasDerivAt (quadratic t B ∘ p) (spatialRate t B x v) 0 := by
    refine (((h₁.div_const B).pow 2).add ((h₂.pow 2).const_mul (1+t))).congr_deriv ?_
    rw [h₀]
    norm_num [spatialRate]

  have hl : HasDerivAt (level D n i t B ∘ p) (frequency D n * spatialRate t B x v) 0 :=
    (((hq.sub_const (100*D^2)).const_mul (frequency D n)).add_const (2*(i:ℝ)))
  have hs := ((show ContDiff ℝ 1 smoothTransition from smoothTransition.contDiff).differentiable
    one_ne_zero ((level D n i t B ∘ p) 0)).hasDerivAt
  apply h.unique
  refine ((hs.comp 0 hl).const_sub 1).congr_deriv ?_
  rw [Function.comp_apply,h₀,neg_mul]

theorem mask_time {r : ℝ → ℝ} (h : HasDerivAt r b t) (hb : 0 < r t)
    (D : ℝ) (n i : ℕ) (x : Point) :
    HasDerivAt (fun s => mask D n i s (r s) x) (maskRate D n i t (r t) b x) t := by
  have h₁ := (hasDerivAt_const t x.1).div h hb.ne'
  have h₂ := ((hasDerivAt_id' t).const_add 1).mul_const (x.2^2)
  have hq : HasDerivAt (fun s => quadratic s (r s) x) (timeRate (r t) b x) t := by
    refine ((h₁.pow 2).add h₂).congr_deriv ?_
    norm_num [timeRate]
    field_simp
  have hl : HasDerivAt (fun s => level D n i s (r s) x)
      (frequency D n * timeRate (r t) b x) t :=
    ((hq.sub_const (100*D^2)).const_mul (frequency D n)).add_const (2*(i:ℝ))
  have hs := ((show ContDiff ℝ 1 smoothTransition from smoothTransition.contDiff).differentiable
    one_ne_zero (level D n i t (r t) x)).hasDerivAt
  exact ((hs.comp t hl).const_sub 1).congr_deriv (neg_mul _ _).symm


theorem spatial_bound (hD : 0 < D) (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1 ≤ B) (h : mask D n i t B x ≠ 0) (v : Point) :
    |spatialRate t B x v| ≤ 66*D*‖v‖ := by
  obtain ⟨h₁,h₂⟩ := mask_active_bound hD hn ht.1 h
  have hv : |v.1/B| ≤ ‖v‖ := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
    exact (div_le_self (abs_nonneg _) hb).trans (norm_fst_le v)
  have hx := mul_le_mul h₁ hv (abs_nonneg _) (by positivity)
  have hy := mul_le_mul h₂ (show |v.2| ≤ ‖v‖ from norm_snd_le v) (abs_nonneg _) (by positivity)
  have hy' := mul_le_mul (show 1+t ≤ 2 by linarith [ht.2]) hy
    (by positivity) (by norm_num)
  unfold spatialRate
  apply le_trans (abs_add_le _ _)
  simp only [abs_mul,abs_of_nonneg (show 0 ≤ 1+t by linarith [ht.1]),
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [hx,hy']

theorem mask_fderiv (hD : 0 < D) (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1 ≤ B) (i : ℕ) (x v : Point) :
    |fderiv ℝ (mask D n i t B) x v| ≤ 66*rampCost*n/D * ‖v‖ := by
  have hk := rampCost_one
  have hk₀ := zero_lt_one.trans_le hk
  have hp := frequency_pos hD hn
  by_cases hx : mask D n i t B x = 0
  · have hm : IsLocalMin (mask D n i t B) x :=
      Filter.Eventually.of_forall fun y => hx.trans_le (mask_mem D n i t B y).1
    rw [hm.fderiv_eq_zero]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity

  rw [mask_derivative,abs_mul,abs_neg,abs_mul,abs_of_pos hp]
  have hs := mul_le_mul_of_nonneg_left (spatial_bound hD hn ht hb hx v) hp.le
  refine (mul_le_mul (bound_transition.choose_spec.2 _) hs (by positivity)
    (zero_le_one.trans hk)).trans_eq ?_
  change rampCost * (frequency D n * (66*D*‖v‖)) = _
  unfold frequency
  field_simp

theorem mask_cb (hD : 0 < D) (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1 ≤ B) (hc : 66*rampCost*n ≤ D) (i : ℕ) :
    Cb 1 (mask D n i t B) 1 := by
  refine ⟨(mask_smooth _ _ _ _ _).of_le (by simp),zero_le_one,?_⟩
  intro w hw x
  cases w with
  | nil =>
    change |mask D n i t B x| ≤ 1
    rw [abs_of_nonneg (mask_mem D n i t B x).1]
    exact (mask_mem D n i t B x).2
  | cons j w =>
    have he : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
    subst w
    have h := mask_fderiv hD hn ht hb i x (axis j)
    have hv : ‖axis j‖ = 1 := by cases j <;> simp [axis,Prod.norm_def]
    rw [hv,mul_one] at h
    change |fderiv ℝ (mask D n i t B) x ((1:ℝ) • axis j)| ≤ 1
    rw [one_smul]
    exact h.trans ((div_le_one hD).mpr hc)

end GsqgSingular.BareGlue
