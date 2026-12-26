/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstProfile
public import GsqgSingular.StripLimitPoint

@[expose] public section

/-!
# Horizontal recentering of the first profile

The torus correction is only periodic on the full horizontal circle.
Recentring the scalar and its plane comparison together avoids assuming
a shorter period for that correction.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame FirstProfile GraphLevel FirstStretch
open GraphKernel (firstWave)
open OldField (Profile Uniform safe scaled zero_column)
set_option maxRecDepth 4096

variable {α δ P e D f κ t l ε A : ℝ} {hP : 0 < P} {φ : ℝ → ℝ} {u : ℝ → ℂ} {F : Path}
    {z : Point} {g : Field}

def centreShift {Y : Type*} (a : Point) (g : Point → Y) := fun x => g (x+a)

theorem centreShift_smooth (hg : SmoothPeriodic g) (a : Point) :
    SmoothPeriodic (centreShift a g) := by
  convert StripLimit.translated_smooth hg a using 1
  funext x
  exact congrArg g (add_comm _ _)

theorem centreShift_uniform (h : Uniform A g) (a : Point) : Uniform A (centreShift a g) :=
  ⟨h.measurable.comp (measurable_id.add measurable_const),fun _ => h.bound _⟩

theorem centreShift_rescale (δ : ℝ) (g : Field) (a z : Point) :
    rescale δ (centreShift (δ • a) g) z = rescale δ g (z+a) := by
  simp only [rescale_apply,centreShift,smul_add]

theorem centreShift_velocity (ha : 1 < α) (hu : α < 2) (hg : SmoothPeriodic g)
    (a : Point) :
    Synthesis.velocity α (centreShift a g) = centreShift a (Synthesis.velocity α g) := by
  have h := StripLimit.translated_velocity ha hu hg (Synthesis.velocity_smooth hu.le hg).continuous
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu.le hg) a
  unfold centreShift
  simpa only [add_comm a] using h.symm

theorem centreShift_scaled (ha : 1 < α) (hu : α < 2) (hg : SmoothPeriodic g)
    (δ : ℝ) (a : Point) :
    scaled δ (1,0) 0 (δ^α • Synthesis.velocity α (centreShift (δ • a) g)) =
      centreShift a (scaled δ (1,0) 0 (δ^α • Synthesis.velocity α g)) := by
  rw [centreShift_velocity ha hu hg]
  funext x
  have hr (z : Point) : rotation (1,0) z = z := by simp [rotation_apply]
  have hz (v : Point) : (0 : Mat) v = 0 := rfl
  simp only [centreShift,OldField.scaled,mat_smul,Pi.smul_apply,hr,smul_add,hz]

theorem centreShift_safe (α : ℝ) (a : Point) (g : Field) :
    safe α (centreShift a g) = centreShift a (safe α g) := OldField.safe_shift _ _ _

theorem centreShift_fderiv (V : Point → Point) (a z : Point) :
    fderiv ℝ (centreShift a V) z = fderiv ℝ V (z+a) := by
  unfold centreShift
  rw [fderiv_comp_add_right]

theorem centreShift_strip (φ : ℝ → ℝ) (X : ℝ) :
    centreShift (X,0) (OldField.strip φ) = OldField.strip φ := by
  funext z
  simp [centreShift,OldField.strip]

theorem first_vertical (h : Perturbation δ f l D (flat hP δ (signedDensity φ))
      (leading hP κ δ (signedDensity φ) (firstWave u)) F)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hπ : δ*P = 2*π)
    (ht : t ∈ full l) (hz : |z.2| ≤ δ⁻¹) :
    |rescale δ (F t) z - OldField.strip φ z -
      waveAt l f t * harmonic κ (signedDensity φ) u z| ≤
      D * (noise l + FirstStretch.freq l ^ 2) := by
  have hδ := h.pos
  have hc : GraphLevel.center hP z.2 = z.2 := by
    by_contra hn
    have hx := (GraphLevel.center_gap hP hn).trans (abs_sub _ _)
    have hy := hz.trans (strip_length hδ hπ)
    linarith only [hP,hx,hy,GraphLevel.abs_center hP z.2]
  have hh := h.taylor t ht (δ • z)
  simpa only [rescale_apply,leading,harmonic,flat,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    inv_mul_cancel_left₀ hδ.ne',hc,zero_column hp he,OldField.strip] using hh

theorem first_shifted (h : Perturbation δ f l D (flat hP δ (signedDensity φ))
      (leading hP κ δ (signedDensity φ) (firstWave u)) F)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hπ : δ*P = 2*π)
    (hl : 4 ≤ δ⁻¹) (hε : 0 < ε) (ht : t ∈ full l) (hb : ∀ x, |F t x| ≤ 1)
    (X : ℝ) :
    let G := centreShift (δ • (X,0)) (F t)
    let Y := centreShift (X,0) (harmonic κ (signedDensity φ) u)
    Profile δ δ⁻¹ ε (1,0) G (rescale δ G) ∧
    ∀ z ∈ Metric.closedBall (0:Point) δ⁻¹,
      |rescale δ G z - OldField.strip φ z - waveAt l f t * Y z| ≤
        D * (noise l + FirstStretch.freq l ^ 2) := by
  intro G Y
  have hδ := h.pos
  have hg := centreShift_smooth (h.regular _ ht) (δ • (X,0))
  have hflat : OldField.Plateau δ⁻¹ (rescale δ G) := by
    intro z _ hy
    let a := z + (X,0)
    have hz : |a.2| ≤ 1/2 := by simpa [a] using hy
    have hc : GraphLevel.center hP a.2 = a.2 := by
      by_contra hn
      have hx := (GraphLevel.center_gap hP hn).trans (abs_sub _ _)
      linarith only [hP,hl,hx,hz,strip_length hδ hπ,GraphLevel.abs_center hP a.2]
    have hy' : |(δ • a).2| ≤ 17/20*δ := by
      rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hδ]
      linarith only [hδ,mul_le_mul_of_nonneg_left hz hδ.le]
    rw [show G = centreShift (δ • (X,0)) (F t) from rfl,centreShift_rescale,rescale_apply]
    change F t (δ • a) = 1
    rw [h.constant _ ht _ hy']
    simp only [flat,Prod.smul_snd,smul_eq_mul,inv_mul_cancel_left₀ hδ.ne',hc,
      zero_column hp he]
    exact hp.plateau he (by linarith only [he,hz])
  refine ⟨⟨hδ,hl,hε,by norm_num [dot],hg,fun x => hb _,
    (hg.1.continuous.comp (δ • rotation (1,0)).continuous).measurable,
    fun x => hb _,hflat,hflat,?_⟩,?_⟩
  · simpa [rescale] using (sq_nonneg ε)
  · intro z hz
    have hy : |(z+(X,0)).2| ≤ δ⁻¹ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
    have hlocal := first_vertical h hp he hπ ht hy
    have hs := congrFun (centreShift_strip φ X) z
    rw [show G = centreShift (δ • (X,0)) (F t) from rfl,centreShift_rescale,← hs]
    exact hlocal

end GsqgSingular.OldFlow
end
