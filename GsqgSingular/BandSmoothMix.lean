/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothCoupled
public import GsqgSingular.BandSmoothCoef

@[expose] public section

/-!
# The two normalized components up to the neutral frequency

The four parameters are the shear, the nonnegative phase speed,
the frequency weight and the squared phase speed divided by that
weight. The algebra does not use a lower bound on the phase speed
or on the weight.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ComplexConjugate ContDiff
namespace GsqgSingular.Band.Smooth
open Horizontal.VerticalJet

variable {q R ε k B a wgt r : ℝ} {φ : ℝ → ℝ}

abbrev Parameters := (ℝ × ℝ) × (ℝ × ℝ)

def inverseScale (s : Scales q R ε) (φ : ℝ → ℝ) (p : Parameters) (z : ℝ) :=
  mask z * (denominator s (speed q φ p.1.1 z) p.1.2)⁻¹

def direct (s : Scales q R ε) (φ : ℝ → ℝ) (p : Parameters) (z : ℝ) : ℂ :=
  inverseScale s φ p z • ((speed q φ p.1.1 z : ℂ) +
    Complex.I * (((p.2.1+p.2.2)/2:ℝ):ℂ))

def reverse (s : Scales q R ε) (φ : ℝ → ℝ) (p : Parameters) (z : ℝ) : ℂ :=
  inverseScale s φ p z • (Complex.I * (((p.2.2-p.2.1)/2:ℝ):ℂ))

def mixing (u wgt r : ℝ) (f : ℂ) : ℂ :=
  ((u*f.re + r*f.im : ℝ) : ℂ) + Complex.I * ((u*f.im - wgt*f.re : ℝ) : ℂ)

theorem mixing_reflect (u wgt r : ℝ) (f : ℂ) :
    mixing (-u) wgt r (-conj f) = conj (mixing u wgt r f) := by
  simp [mixing]
  ring

theorem mixing_inverse (u wgt r : ℝ) (f : ℂ) :
    ((u:ℂ) + Complex.I * (((wgt+r)/2:ℝ):ℂ)) * mixing u wgt r f +
      conj ((Complex.I * (((r-wgt)/2:ℝ):ℂ)) * mixing u wgt r f) =
      ((u^2+wgt*r:ℝ):ℂ)*f := by
  apply Complex.ext <;>
    simp only [mixing,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im] <;> ring

theorem coupling_inverse (s : Scales q R ε) (h : Bump ε φ)
    (hB : 0 ≤ B) (ha : a^2 = wgt*r) {z : ℝ} (hz : z ∈ domain ε) (f : ℂ) :
    direct s φ ((B,a),(wgt,r)) z * mixing (speed q φ B z) wgt r f +
      conj (reverse s φ ((B,a),(wgt,r)) z * mixing (speed q φ B z) wgt r f) = f := by
  have hP := h.probability
  let u := speed q φ B z
  have hu : shield s u = 0 := (shield s).zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact shear_domain_gap s h.profile hB hz)
  have hm : mask z = 1 := mask.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact s.domain_abs hz)
  have hd : denominator s u a = u^2+wgt*r := by rw [denominator,hu,add_zero,ha]
  have hn := Complex.ofReal_ne_zero.mpr (denominator_pos s u a).ne'
  simp only [direct,reverse,inverseScale,hm,one_mul,Complex.real_smul]
  have hh (d : ℝ) (x y w : ℂ) :
      (d:ℂ)*x*w + conj ((d:ℂ)*y*w) = (d:ℂ)*(x*w + conj (y*w)) := by
    rw [mul_assoc,mul_assoc (d:ℂ) y,map_mul,Complex.conj_ofReal,mul_add]
  rw [hh,mixing_inverse,← hd,Complex.ofReal_inv,
    ← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem inverseScale_smooth (s : Scales q R ε) (h : Bump ε φ) :
    ContDiff ℝ ∞ (Function.uncurry (inverseScale s φ)) ∧
    ContDiff ℝ ∞ (fun w : Parameters × ℝ => speed q φ w.1.1.1 w.2) := by
  let u := fun w : Parameters × ℝ => speed q φ w.1.1.1 w.2
  let a := fun w : Parameters × ℝ => w.1.1.2
  have hu : ContDiff ℝ ∞ u :=
    ((h.shear_smooth s.exponent).comp contDiff_snd).add
      ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).mul contDiff_snd)
  have ha : ContDiff ℝ ∞ a := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hd : ContDiff ℝ ∞ (fun w => denominator s (u w) (a w)) :=
    ((hu.pow 2).add (ha.pow 2)).add ((shield s).contDiff.comp hu)
  have hi := hd.inv (fun w => (denominator_pos s (u w) (a w)).ne')
  exact ⟨(mask.contDiff.comp contDiff_snd).mul hi,hu⟩

theorem coupling_family (s : Scales q R ε) (h : Bump ε φ) (K : Set Parameters) :
    Family K (direct s φ) ∧ Family K (reverse s φ) := by
  obtain ⟨hi,hu⟩ := inverseScale_smooth s h
  have hwgt : ContDiff ℝ ∞ (fun w : Parameters × ℝ => w.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hr : ContDiff ℝ ∞ (fun w : Parameters × ℝ => w.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have h₁ := Complex.ofRealCLM.contDiff.comp ((hwgt.add hr).div_const 2)
  have h₂ := Complex.ofRealCLM.contDiff.comp ((hr.sub hwgt).div_const 2)
  refine ⟨⟨hi.smul ((Complex.ofRealCLM.contDiff.comp hu).add (contDiff_const.mul h₁)),
    tsupport mask,mask.hasCompactSupport,fun _ _ => ?_⟩,
    ⟨hi.smul (contDiff_const.mul h₂),tsupport mask,mask.hasCompactSupport,fun _ _ => ?_⟩⟩
  · intro z hz
    apply subset_tsupport mask
    exact fun he => hz (by simp [direct,inverseScale,he])
  intro z hz
  apply subset_tsupport mask
  exact fun he => hz (by simp [reverse,inverseScale,he])

end GsqgSingular.Band.Smooth
