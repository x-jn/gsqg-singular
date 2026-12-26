/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileAssembly
public import GsqgSingular.FirstProfileLift
public import GsqgSingular.FirstProfileModulus

@[expose] public section

/-!
# Small graph estimates imply the physical first-wave estimates

The time derivative is evaluated on the whole closed strip interval.
The proof uses no regularity of a trial source in space or time.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FirstStretch FirstScale GraphLevel
open scoped Real ContDiff

variable {P f δ e L D B t : ℝ} {p : ℝ → ℝ} {Z : Event → ℝ} {M : Point → ℝ}

def price (B D : ℝ) := 8*B*D + 6*B*D^2

theorem price_nn (hb : 0 ≤ B) (hd : 0 ≤ D) : 0 ≤ price B D := by
  unfold price
  positivity

theorem graph_small (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, D * FirstStretch.freq L ≤ 1/32 := by
  exact (freq_limit.const_mul D).eventually (ge_mem_nhds (by norm_num))

theorem graph (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hL : 0 < L) (hD : 0 ≤ D) (hB : 0 ≤ B) (hsmall : D * FirstStretch.freq L ≤ 1/32)
    (A : Admissible e (Icc (-(time L)) 0) p Z) (hn : Normalized e p)
    (hp : ContDiff ℝ ∞ p) (hb : ∀ y, |p y| ≤ B) (hd : ∀ y w, |p y - p w| ≤ B * |y-w|)
    (hg : ∀ t ∈ full L, SmoothPeriodic (scalar hP (time L) f δ p Z t))
    (hm : SmoothPeriodic (leading hP f δ p M))
    (hz : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands e, |Z ((t-time L,x),y)| ≤ D * FirstStretch.freq L)
    (hv : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands e,
      ‖fderivWithin ℝ Z (shape (Icc (-(time L)) 0) (bands e))
        ((t-time L,x),y) ((0,0),1)‖ ≤ D * FirstStretch.freq L)
    (ht : ∀ s ∈ Icc (-(time L)) 0, ∀ x, ∀ y ∈ bands e,
      ‖fderivWithin ℝ Z (shape (Icc (-(time L)) 0) (bands e))
        ((s,x),y) ((1,0),0)‖ ≤ D * FirstStretch.freq L)
    (hc : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands e,
      |Z ((t-time L,x),y) - waveAt L f t * M (x,y)| ≤ D * noise L) :
    Perturbation δ f L (price B D) (flat hP δ p) (leading hP f δ p M)
      (scalar hP (time L) f δ p Z) := by
  have hT : 0 < time L := by unfold time; positivity
  have hf := freq_pos hL
  have hn₀ : 0 ≤ noise L := by unfold noise; positivity
  have hD' := mul_nonneg hD hf.le
  refine ⟨hδ,flat_axis hP δ p,flat_regular hP hw hδ hs hT A hn hp,hm,hg,?_,
    leading_plateau hP hw hδ A M f,?_,?_,?_⟩
  · intro t he z h₀
    rw [flat_shape hP hw hδ hs hT A hn z h₀]
    exact (scalar_shape hP hw hδ hs hT A hn he
      (fun x y hy => (hz t he x y hy).trans hsmall) f z).1 h₀
  · intro t he z
    refine (scalar_small hP A he hB hD' hb (hz t he) f δ z).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      unfold price
      linarith only [show 0 ≤ B*D by positivity,show 0 ≤ B*D^2 by positivity]) hf.le
  · intro t he u hu z
    have hl x y hy := temporal_lip (x := x) A hy (fun q hq => ht q hq x y hy) he hu
    refine (scalar_compare hP A A he hu hB (mul_nonneg hD' (abs_nonneg _)) hb
      (vertical_half A (first_mem he)) hl f δ z).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hf.le) (abs_nonneg _)
  · intro t he z
    have hl (x y : ℝ) (hy : y ∈ bands e) (w : ℝ) (hw : w ∈ bands e) :=
      vertical_lip A (first_mem he) hD' (hz t he x) (hv t he x) hy hw
    refine (scalar_taylor hP A he hB hB (by positivity) hD' (mul_nonneg hD hn₀)
      hb hd (hz t he) hl (hc t he) f δ z).trans ?_
    unfold price
    linarith only [show 0 ≤ B*D*noise L by positivity,
      show 0 ≤ B*D^2*noise L by positivity,show 0 ≤ B*D*FirstStretch.freq L^2 by positivity]

end GsqgSingular.FirstProfile
