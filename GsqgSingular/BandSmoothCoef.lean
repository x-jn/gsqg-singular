/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothShear
public import GsqgSingular.BandSmoothFamily

@[expose] public section

/-!
# Smooth local inverse of the shear coefficient

At points of the strip the shear is separated from zero. A bump
supported in the complementary range makes the inverse smooth on
every parameter fiber, even at zero phase rate.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band.Smooth
open Horizontal.VerticalJet

variable {ε q R k B a : ℝ} {φ : ℝ → ℝ}

def mask : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩

def shield (s : Scales q R ε) : ContDiffBump (0:ℝ) :=
  ⟨gap q R/2,gap q R,half_pos s.gap_pos,half_lt_self s.gap_pos⟩

def denominator (s : Scales q R ε) (u a : ℝ) : ℝ := u^2 + a^2 + shield s u

def speed (q : ℝ) (φ : ℝ → ℝ) (B z : ℝ) : ℝ := U (density φ) q z + B*z

def amplitude (s : Scales q R ε) (φ : ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ) : ℂ :=
  let u := speed q φ p.1 z
  (mask z * (denominator s u p.2)⁻¹ : ℝ) • ((u:ℂ) + Complex.I * (p.2:ℂ))

def feedback (s : Scales q R ε) (φ : ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ) : ℂ :=
  (-deriv (b φ) z : ℝ) • amplitude s φ p z

theorem denominator_pos (s : Scales q R ε) (u a : ℝ) : 0 < denominator s u a := by
  rw [denominator]
  rcases eq_or_ne u 0 with rfl | hu
  · rw [(shield s).one_of_mem_closedBall (Metric.mem_closedBall_self (shield s).rIn_pos.le)]
    positivity
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu)
    (sq_nonneg _)) (shield s).nonneg

theorem amplitude_inverse (s : Scales q R ε) (h : Bump ε φ) (hB : 0 ≤ B)
    {z : ℝ} (hz : z ∈ domain ε) (a : ℝ) :
    amplitude s φ (B,a) z * ((speed q φ B z:ℂ) - Complex.I * (a:ℂ)) = 1 := by
  have hp := h.probability
  let u := speed q φ B z
  have hu : shield s u = 0 := (shield s).zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact shear_domain_gap s h.profile hB hz)
  have hm : mask z = 1 := mask.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact s.domain_abs hz)
  have hd : denominator s u a = u^2+a^2 := by rw [denominator,hu,add_zero]
  have hn : ((denominator s u a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denominator_pos s u a).ne'
  have he : ((u:ℂ) + Complex.I * (a:ℂ)) * ((u:ℂ) - Complex.I * (a:ℂ)) =
      ((denominator s u a : ℝ) : ℂ) := by
    rw [hd]
    push_cast
    linear_combination -(a:ℂ)^2 * Complex.I_sq
  change ((mask z * (denominator s u a)⁻¹ : ℝ) • ((u:ℂ) + Complex.I * (a:ℂ))) *
    ((u:ℂ) - Complex.I * (a:ℂ)) = 1
  rw [hm,one_mul,Complex.real_smul,Complex.ofReal_inv,mul_assoc,he,inv_mul_cancel₀ hn]

theorem amplitude_family (s : Scales q R ε) (h : Bump ε φ) (K : Set (ℝ × ℝ)) :
    Family K (amplitude s φ) := by
  let u := fun w : (ℝ × ℝ) × ℝ => speed q φ w.1.1 w.2
  let a := fun w : (ℝ × ℝ) × ℝ => w.1.2
  have hu : ContDiff ℝ ∞ u :=
    ((h.shear_smooth s.exponent).comp contDiff_snd).add
      ((contDiff_fst.comp contDiff_fst).mul contDiff_snd)
  have ha : ContDiff ℝ ∞ a := contDiff_snd.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun w => denominator s (u w) (a w)) :=
    ((hu.pow 2).add (ha.pow 2)).add ((shield s).contDiff.comp hu)
  have hi := hd.inv (fun w => (denominator_pos s (u w) (a w)).ne')
  have hf : ContDiff ℝ ∞ (fun w => (u w : ℂ) + Complex.I * (a w : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hu).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ha))
  refine ⟨((mask.contDiff.comp contDiff_snd).mul hi).smul hf,
    tsupport mask,mask.hasCompactSupport,fun p _ => ?_⟩
  intro z hz
  apply subset_tsupport mask
  intro h₀
  exact hz (by simp [amplitude,h₀])

theorem feedback_family (s : Scales q R ε) (h : Bump ε φ) (K : Set (ℝ × ℝ)) :
    Family K (feedback s φ) := by
  have h₁ := amplitude_family s h K
  have h₂ : ContDiff ℝ ∞ (fun z => -deriv (b φ) z) := by
    have he : (fun z => -deriv (b φ) z) = fun z => φ z ^ 2 - φ (-z)^2 := by
      funext z
      rw [(h.b_deriv z).deriv,neg_sub]
    rw [he]
    exact (h.smooth.pow 2).sub ((h.smooth.comp contDiff_id.neg).pow 2)
  obtain ⟨A,hA,hc⟩ := h₁.support
  refine ⟨(h₂.comp contDiff_snd).smul h₁.smooth,A,hA,fun p hp => ?_⟩
  exact fun _ hz => hc p hp (fun he => hz (by simp [feedback,he]))

end GsqgSingular.Band.Smooth
