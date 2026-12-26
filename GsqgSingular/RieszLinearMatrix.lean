/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearGraph

@[expose] public section

/-!
# Exact matrix of a periodic harmonic at the origin

The real and imaginary parts of the one-dimensional convolution are
smooth by restriction of the true potential and velocity. No derivative
of a singular integrand is needed at this stage.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Synthesis (velocity potential)
open Stretch (entries)

variable {α δ L ε R : ℝ} {φ : ℝ → ℝ} {F : ℝ → ℂ} {n : ℤ}

def modeRe (α L k : ℝ) (F : ℝ → ℂ) (Y : ℝ) := (profileMode α L k F Y).re
def modeIm (α L k : ℝ) (F : ℝ → ℂ) (Y : ℝ) := (profileMode α L k F Y).im

def verticalLine (δ y : ℝ) : Point := (0,δ*y)

theorem verticalLine_smooth (δ : ℝ) : ContDiff ℝ ∞ (verticalLine δ) := by
  unfold verticalLine
  fun_prop

theorem verticalLine_deriv (δ y : ℝ) :
    HasDerivAt (verticalLine δ) (δ • ((0,1):Point)) y := by
  simpa using! (hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_const_mul (x:=y) δ)

theorem potential_axis (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) :
    potential α (angularWave α δ n F) ∘ verticalLine δ =
      fun t => δ^2 * modeRe α L (δ*n) F t := by
  funext t
  simp only [Function.comp_apply,wave_potential ha hu hL hδ hper hn hp hF,verticalLine,
    mul_zero,GraphKernel.phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    mul_div_cancel_left₀ _ hδ.ne',modeRe]

theorem vertical_axis (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) :
    (fun z => (velocity α (angularWave α δ n F) z).2) ∘ verticalLine δ =
      fun t => -(δ^2*n) * modeIm α L (δ*n) F t := by
  funext t
  simp only [Function.comp_apply,wave_vertical ha hu hL hδ hper hn hp hF,verticalLine,
    mul_zero,GraphKernel.phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    mul_div_cancel_left₀ _ hδ.ne',modeIm,Complex.I_mul_re]
  ring

theorem modeParts_smooth (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (modeRe α L (δ*n) F) ∧ ContDiff ℝ ∞ (modeIm α L (δ*n) F) := by
  have hs := angular_smooth hδ hper hp hF α n
  have hr := (Synthesis.potential_regular hu.le hs).1.comp (verticalLine_smooth δ)
  have hi := (Synthesis.velocity_smooth hu.le hs).snd.comp (verticalLine_smooth δ)
  rw [potential_axis ha hu hL hδ hper hn hp hF] at hr
  rw [vertical_axis ha hu hL hδ hper hn hp hF] at hi
  have hn' : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  constructor
  · convert (contDiff_const (c:=((δ^2)⁻¹:ℝ))).mul hr using 1
    funext x
    exact (inv_mul_cancel_left₀ (pow_ne_zero 2 hδ.ne') _).symm
  · convert (contDiff_const (c:=((-(δ^2*n))⁻¹:ℝ))).mul hi using 1
    funext x
    exact (inv_mul_cancel_left₀ (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hδ.ne') hn')) _).symm

theorem horizontal_axis (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) :
    (fun z => (velocity α (angularWave α δ n F) z).1) ∘ verticalLine δ =
      fun t => -δ * deriv (modeRe α L (δ*n) F) t := by
  funext t
  have hs := angular_smooth hδ hper hp hF α n
  have h₁ := ((Synthesis.potential_regular hu.le hs).1.differentiable (by simp)
    (verticalLine δ t)).hasFDerivAt.comp_hasDerivAt t (verticalLine_deriv δ t)
  rw [potential_axis ha hu hL hδ hper hn hp hF,map_smul,smul_eq_mul] at h₁
  have h₂ := (((modeParts_smooth ha hu hL hδ hper hn hp hF).1.differentiable
    (by simp) t).hasDerivAt).const_mul (δ^2)
  have he := h₁.unique h₂
  simp only [Function.comp_apply,Synthesis.velocity_as_potential hu.le hs,Synthesis.rotatedGradient]
  apply mul_left_cancel₀ hδ.ne'
  rw [mul_neg,he]
  ring

theorem angular_matrix (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) :
    let k := δ*n
    entries (fderiv ℝ (velocity α (angularWave α δ n F)) 0) =
      ⟨k * deriv (modeIm α L k F) 0, -deriv (deriv (modeRe α L k F)) 0,
       -(k^2) * modeRe α L k F 0, -k * deriv (modeIm α L k F) 0⟩ := by
  intro k
  let w := angularWave α δ n F
  let v := velocity α w
  have hs := angular_smooth hδ hper hp hF α n
  have hc : ContDiff ℝ ∞ v := Synthesis.velocity_smooth hu.le hs
  have hd := (hc.differentiable (by simp) 0).hasFDerivAt
  have ht := congrFun (FourierDeriv.divergence_free (hc.of_le (by simp))
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu.le hs)) 0
  rw [FourierDeriv.divergence,hd.fst.fderiv,hd.snd.fderiv] at ht
  obtain ⟨hr,hi⟩ := modeParts_smooth ha hu hL hδ hper hn hp hF
  have h₁ := hd.fst.comp_hasDerivAt_of_eq 0 (verticalLine_deriv δ 0)
    (show 0 = verticalLine δ 0 by ext <;> simp [verticalLine])
  have h₂ := hd.snd.comp_hasDerivAt_of_eq 0 (verticalLine_deriv δ 0)
    (show 0 = verticalLine δ 0 by ext <;> simp [verticalLine])
  rw [horizontal_axis ha hu hL hδ hper hn hp hF,map_smul,smul_eq_mul] at h₁
  rw [vertical_axis ha hu hL hδ hper hn hp hF,map_smul,smul_eq_mul] at h₂
  have h₃ := h₁.unique ((((contDiff_infty_iff_deriv.mp hr).2).differentiable (by simp) 0).hasDerivAt.const_mul (-δ))
  have h₄ := h₂.unique ((hi.differentiable (by simp) 0).hasDerivAt.const_mul (-(δ^2*n)))
  let D := fderiv ℝ v 0
  change (D (1,0)).1 + (D (0,1)).2 = 0 at ht
  change δ * (D (0,1)).1 = _ at h₃
  change δ * (D (0,1)).2 = _ at h₄
  have hb : (D (0,1)).1 = -deriv (deriv (modeRe α L k F)) 0 := by
    apply mul_left_cancel₀ hδ.ne'
    rw [h₃,neg_mul,mul_neg]
  have hm : (D (0,1)).2 = -k * deriv (modeIm α L k F) 0 := by
    apply mul_left_cancel₀ hδ.ne'
    rw [h₄]
    unfold k
    ring
  have ha' : (D (1,0)).1 = k * deriv (modeIm α L k F) 0 := by linarith
  change entries D = _
  rw [entries,ha',hb,hm,show (D (1,0)).2 = -(k^2)*modeRe α L k F 0 from
    wave_lower_left ha hu hL hδ hper hn hp hF]

end GsqgSingular.Riesz
