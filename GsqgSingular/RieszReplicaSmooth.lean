/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszReplicaGraph
public import GsqgSingular.RieszRecover
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Localization of the remote vertical images

The images are regular even on the diagonal. A compactly supported
extension can be convolved with an arbitrary L¹ scalar. The shear
comes from the genuine smooth velocity on the torus.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.Riesz

variable {α δ L k a ε : ℝ} {φ : ℝ → ℝ} {n : ℤ} {g : ℝ → ℂ}

theorem modeError_smooth (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (k : ℝ) :
    ContDiffOn ℝ ∞ (modeError α δ k) {v | |δ*v| < π} := by
  let U := {v : ℝ | |δ*v| < π}
  have ho : IsOpen U := isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
  have hd (j : ℕ) : DifferentiableOn ℝ (iteratedDeriv j (modeError α δ k)) U :=
    fun _ hv => (modeError_hasDerivAt ha hu hδ k hv j).differentiableAt.differentiableWithinAt
  have hc (m j : ℕ) : ContDiffOn ℝ m (iteratedDeriv j (modeError α δ k)) U := by
    induction m generalizing j with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact (hd j).continuousOn
    | succ m ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho,← iteratedDeriv_succ]
      exact ⟨hd j,by simp,ih (j+1)⟩
  exact contDiffOn_infty.mpr fun m => by simpa only [iteratedDeriv_zero] using hc m 0

def imageMask : ContDiffBump (0:ℝ) := ⟨3,4,by norm_num,by norm_num⟩

def localizedImage (α δ k v : ℝ) : ℂ :=
  imageMask v • ((modeError α δ k v).re : ℂ)

theorem localizedImage_eq (ha : 1 < α) (hu : α < 2) (hL : 10*π < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0) {v : ℝ} (hv : |v| ≤ 3) :
    localizedImage α δ (δ*n) v = (replica α L (δ*n) v:ℂ) := by
  have he : imageMask v = 1 := imageMask.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact hv)
  rw [localizedImage,he,one_smul,replica_eq ha hu hL hδ hper hn (by linarith)]

theorem localizedImage_smooth (ha : 1 < α) (hu : α < 2) (hL : 10*π < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (k : ℝ) :
    HasCompactSupport (localizedImage α δ k) ∧ ContDiff ℝ ∞ (localizedImage α δ k) := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact imageMask.hasCompactSupport ?_,?_⟩
  · intro v hv
    exact subset_tsupport imageMask (show imageMask v ≠ 0 from
      fun h => hv (by rw [localizedImage,h,zero_smul]))
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  rcases le_or_gt |v| 4 with hv|hv
  · have h₀ : 0 < L := by linarith [pi_pos]
    have hd : δ < 1/5 := (mul_lt_mul_iff_of_pos_right h₀).mp (by linarith)
    have hw : |δ*v| < π := by
      rw [abs_mul,abs_of_pos hδ]
      linarith [mul_le_mul_of_nonneg_left hv hδ.le,two_le_pi]
    have ht := (modeError_smooth ha hu hδ k).contDiffAt
      ((isOpen_lt (continuous_const.mul continuous_id).abs continuous_const).mem_nhds hw)
    exact imageMask.contDiff.contDiffAt.smul
      ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt.comp v ht)
  apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hv)] with t ht
  have h : imageMask t = 0 := imageMask.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]
    exact ht.le)
  rw [localizedImage,h,zero_smul]

def imagePotential (α δ k : ℝ) (g : ℝ → ℂ) (t : ℝ) :=
  ∫ z, g z * localizedImage α δ k (t-z)

theorem imagePotential_smooth (ha : 1 < α) (hu : α < 2) (hL : 10*π < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (hg : Integrable g) (k : ℝ) :
    ContDiff ℝ ∞ (imagePotential α δ k g) ∧
      ∀ t, Integrable (fun z => g z * localizedImage α δ k (t-z)) := by
  obtain ⟨hc,hd⟩ := localizedImage_smooth ha hu hL hδ hper k
  let M := ContinuousLinearMap.mul ℝ ℂ
  exact ⟨hc.contDiff_convolution_right M hg.locallyIntegrable hd,
    hc.convolutionExists_right M hg.locallyIntegrable hd.continuous⟩

theorem shear_smooth (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    ContDiff ℝ ∞ (shear φ α L) := by
  have hv : ContDiff ℝ ∞ (steadyVelocity φ α L δ) := by
    rw [steady_eq ha hu hL hδ hper he p]
    exact Synthesis.velocity_smooth hu.le (steady_smooth hL hδ hper he p)
  convert (hv.fst.comp (verticalLine_smooth δ)).div_const δ using 1
  funext t
  simp only [Function.comp_apply,steadyVelocity,verticalLine,mul_div_cancel_left₀ _ hδ.ne']

def divider (φ : ℝ → ℝ) (α L a t : ℝ) := (shear φ α L t:ℂ) - Complex.I*a

def feedback (φ : ℝ → ℝ) (α L a t : ℝ) :=
  (GraphLevel.signedDensity φ t:ℂ) * (divider φ α L a t)⁻¹

theorem divider_ne (hp : 0 < a) (φ : ℝ → ℝ) (α L t : ℝ) : divider φ α L a t ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [divider,Complex.sub_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,
    Complex.zero_im] at hi
  linarith

theorem inverse_smooth (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (hp : 0 < a) :
    ContDiff ℝ ∞ (fun t => (divider φ α L a t)⁻¹) :=
  ((Complex.ofRealCLM.contDiff.comp (shear_smooth ha hu hL hδ hper he p)).sub
    (contDiff_const (c:=Complex.I*a))).inv (divider_ne hp φ α L)

theorem feedback_smooth (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (hp : 0 < a) :
    ContDiff ℝ ∞ (feedback φ α L a) ∧ HasCompactSupport (feedback φ α L a) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp (GraphLevel.signedDensity_smooth p)).mul
    (inverse_smooth ha hu hL hδ hper he p hp),?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc (-(5/4:ℝ)) (5/4)) from isCompact_Icc) ?_
  intro t ht
  by_contra h
  have hw := b'_supported he p t (le_of_not_ge (mt abs_le.mp h))
  apply ht
  simp only [feedback,← derivative_eq_signed p,hw,Complex.ofReal_zero,zero_mul]

def rowIntegral (α L k : ℝ) (g : ℝ → ℂ) (t : ℝ) :=
  ∫ z, g z * (periodicBlock (α-1) L k (t-z):ℂ)

theorem rowIntegral_split (ha : 1 < α) (hu : α < 2) (hL : 10*π < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (hi : Integrable g) (hs : ∀ z, 5/4 ≤ |z| → g z = 0) {t : ℝ} (ht : |t| ≤ 5/4)
    (hw : Integrable (fun z => g z * (block (α-1) (δ*n) (t-z):ℂ))) :
    rowIntegral α L (δ*n) g t =
      Band.potential (α-1) (δ*n) g t + imagePotential α δ (δ*n) g t := by
  rw [Band.potential,imagePotential,← integral_add hw
    ((imagePotential_smooth ha hu hL hδ hper hi _).2 t)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  rcases le_total (5/4) |z| with hz|hz
  · simp [hs z hz]
  have hv : |t-z| ≤ 3 := (abs_sub _ _).trans (by linarith)
  dsimp only
  rw [localizedImage_eq ha hu hL hδ hper hn hv,replica,Complex.ofReal_sub]
  ring

end GsqgSingular.Riesz
