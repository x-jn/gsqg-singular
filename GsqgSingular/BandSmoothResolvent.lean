/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothCoef

@[expose] public section

/-!
# A normalized local inverse at every real resolvent parameter

The parameters are the growth and the signed horizontal wave number
divided by the sum of their magnitudes. The extra square in the
denominator vanishes on this curve and prevents a simultaneous zero
in the ambient parameter plane.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band.Smooth
open Horizontal.VerticalJet

variable {ε q R k ζ : ℝ} {φ : ℝ → ℝ}

def unitPair (ζ k : ℝ) : ℝ × ℝ := (ζ/(ζ+|k|),k/(ζ+|k|))
def box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

theorem compact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc

theorem unitPair_spec (hζ : 0 ≤ ζ) (hk : k ≠ 0) :
    unitPair ζ k ∈ box ∧ (unitPair ζ k).1 + |(unitPair ζ k).2| = 1 := by
  have ha := abs_pos.mpr hk
  have hd : 0 < ζ + |k| := by linarith
  have h₁ : 0 ≤ ζ / (ζ+|k|) := by positivity
  have h₂ : ζ / (ζ+|k|) + |k / (ζ+|k|)| = 1 := by
    rw [abs_div,abs_of_pos hd,← add_div,div_self hd.ne']
  unfold unitPair
  exact ⟨⟨⟨h₁,by linarith [abs_nonneg (k/(ζ+|k|))]⟩,abs_le.mp (by linarith)⟩,h₂⟩

def divisor (s : Scales q R ε) (u r t : ℝ) :=
  r^2 + t^2 * (u^2 + shield s u) + (t^2 - (1-r)^2)^2

def localInverse (s : Scales q R ε) (φ : ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ) : ℂ :=
  let u := speed q φ 0 z
  (mask z * (divisor s u p.1 p.2)⁻¹ : ℝ) •
    ((p.1 : ℂ) - Complex.I * (p.2 : ℂ) * (u : ℂ))

def regularFactor (s : Scales q R ε) (φ : ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ) : ℂ :=
  Complex.I * (p.2:ℂ) * localInverse s φ p z

theorem divisor_pos (s : Scales q R ε) (u r t : ℝ) :
    0 < divisor s u r t := by
  have hu : 0 < u^2 + shield s u := by
    simpa only [denominator,sq,zero_mul,add_zero] using denominator_pos s u 0
  unfold divisor
  rcases eq_or_ne r 0 with rfl|hr
  · rcases eq_or_ne t 0 with rfl|ht
    · norm_num
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_ne_zero ht) hu)) (sq_nonneg _)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr)
    (mul_nonneg (sq_nonneg _) hu.le)) (sq_nonneg _)

theorem localInverse_mul (s : Scales q R ε) (h : Bump ε φ)
    {p : ℝ × ℝ} (hp : p.1 + |p.2| = 1) {z : ℝ} (hz : z ∈ domain ε) :
    localInverse s φ p z * ((p.1:ℂ) + Complex.I * (p.2:ℂ) * (speed q φ 0 z:ℂ)) = 1 := by
  have hP := h.probability
  let u := speed q φ 0 z
  have hu : shield s u = 0 := (shield s).zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact shear_domain_gap s h.profile le_rfl hz)
  have hm : mask z = 1 := mask.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact s.domain_abs hz)
  have hd : divisor s u p.1 p.2 = p.1^2 + p.2^2*u^2 := by
    rw [divisor,hu,show 1-p.1 = |p.2| by linarith,sq_abs]
    ring
  have hn := Complex.ofReal_ne_zero.mpr (divisor_pos s u p.1 p.2).ne'
  have he : ((p.1:ℂ) - Complex.I * (p.2:ℂ) * (u:ℂ)) *
      ((p.1:ℂ) + Complex.I * (p.2:ℂ) * (u:ℂ)) =
      ((divisor s u p.1 p.2:ℝ):ℂ) := by
    rw [hd]
    push_cast
    linear_combination -(p.2:ℂ)^2 * (u:ℂ)^2 * Complex.I_sq
  unfold localInverse
  dsimp only
  rw [hm,one_mul,Complex.real_smul,Complex.ofReal_inv,mul_assoc,he,inv_mul_cancel₀ hn]

theorem localInverse_family (s : Scales q R ε) (h : Bump ε φ) :
    Family box (localInverse s φ) := by
  let u := fun w : (ℝ × ℝ) × ℝ => speed q φ 0 w.2
  let r := fun w : (ℝ × ℝ) × ℝ => w.1.1
  let t := fun w : (ℝ × ℝ) × ℝ => w.1.2
  have hu : ContDiff ℝ ∞ u :=
    ((h.shear_smooth s.exponent).comp contDiff_snd).add (contDiff_const.mul contDiff_snd)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ t := contDiff_snd.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun w => divisor s (u w) (r w) (t w)) :=
    ((hr.pow 2).add ((ht.pow 2).mul ((hu.pow 2).add ((shield s).contDiff.comp hu)))).add
      (((ht.pow 2).sub ((contDiff_const.sub hr).pow 2)).pow 2)
  have hi := hd.inv (fun w => (divisor_pos s (u w) (r w) (t w)).ne')
  have hf : ContDiff ℝ ∞ (fun w => (r w:ℂ) - Complex.I * (t w:ℂ) * (u w:ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hr).sub
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ht)).mul
        (Complex.ofRealCLM.contDiff.comp hu))
  refine ⟨((mask.contDiff.comp contDiff_snd).mul hi).smul hf,
    tsupport mask,mask.hasCompactSupport,fun p _ => ?_⟩
  intro z hz
  apply subset_tsupport mask
  intro h₀
  exact hz (by simp [localInverse,h₀])

theorem regularFactor_family (s : Scales q R ε) (h : Bump ε φ) :
    Family box (regularFactor s φ) := by
  have hi := localInverse_family s h
  obtain ⟨A,hA,hc⟩ := hi.support
  have ht : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (w.1.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  refine ⟨(contDiff_const.mul ht).mul hi.smooth,A,hA,fun p hp => ?_⟩
  exact fun _ hz => hc p hp (fun he => hz (by simp [regularFactor,he]))

end GsqgSingular.Band.Smooth
