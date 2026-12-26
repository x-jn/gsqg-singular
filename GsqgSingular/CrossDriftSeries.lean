/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Stability

@[expose] public section

/-!
# The unsymmetrized drift for continuous fields

The error and its velocity need only satisfy Parseval. The third
factor, a component of the smooth background gradient, contributes
an absolutely summable sequence. This gives absolute convergence
before pairing the two error modes, even at the endpoint.
-/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.CrossDrift

variable {α : ℝ} {e W : Field} {V : Point → Point}

private theorem half_sum {a c : Mode → ℂ} (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hc : Summable (fun q => ‖c q‖)) :
    Summable (fun x : Mode × Mode => ‖a x.1‖ ^ 2 * ‖c (-x.1-x.2)‖) := by
  let t := Equiv.prodCongrRight (fun k : Mode => Equiv.subLeft (-k))
  exact t.summable_iff.mpr
    (ha.mul_of_nonneg hc (fun _ => sq_nonneg _) (fun _ => norm_nonneg _))

/-- Absolute convergence with two square-summable sequences in the triad. -/
theorem triple {a b c : Mode → ℂ} (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hb : Summable (fun p => ‖b p‖ ^ 2)) (hc : Summable (fun q => ‖c q‖)) :
    Summable (fun x : Mode × Mode => a x.1 * (b x.2 * c (-x.1-x.2))) := by
  have h := (half_sum ha hc).add
    ((Equiv.prodComm Mode Mode).summable_iff.mpr (half_sum hb hc))
  refine h.of_norm_bounded ?_
  rintro ⟨k,p⟩
  change ‖a k * (b p * c (-k-p))‖ ≤
    ‖a k‖ ^ 2 * ‖c (-k-p)‖ + ‖b p‖ ^ 2 * ‖c (-p-k)‖
  rw [norm_mul, norm_mul, ← mul_assoc,
    show -p-k = -k-p by rw [sub_eq_add_neg, add_comm, sub_eq_add_neg], ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith only [sq_nonneg (‖a k‖ - ‖b p‖), mul_nonneg (norm_nonneg (a k)) (norm_nonneg (b p))]

private theorem component {f g : Field} (hf : Continuous f) (hg : SmoothPeriodic g) (k : Mode) :
    HasSum (fun p => fourier f p * fourier g (k - p)) (fourier (fun x => f x * g x) k) := by
  rw [show (fun x => f x * g x) = fun x => g x * f x from funext fun _ => mul_comm _ _]
  refine ((Equiv.subLeft k).hasSum_iff.mpr (Interaction.product_hasSum hg hf k)).congr_fun ?_
  intro p
  change fourier f p * fourier g (k-p) = fourier g (k-p) * fourier f (k-(k-p))
  rw [sub_sub_cancel, mul_comm]

private theorem split (hW : SmoothPeriodic W) (hl : VelocityLaw α e V) (p q : Mode) :
    rhsTerm α (fourier e) (fourier W) p q =
      -(fourier (fun x => (V x).1) p * fourier (fun x => fderiv ℝ W x (1,0)) q +
        fourier (fun x => (V x).2) p * fourier (fun x => fderiv ℝ W x (0,1)) q) := by
  have hc : ContDiff ℝ 1 W := hW.1.of_le (by simp)
  rw [(hl p).1, (hl p).2, FourierDeriv.fourier_fst hc hW.2, FourierDeriv.fourier_snd hc hW.2]
  unfold rhsTerm wedge
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The negative advection of a smooth background by a continuous velocity. -/
theorem transport_hasSum (hW : SmoothPeriodic W) (hv : Continuous V)
    (hl : VelocityLaw α e V) (k : Mode) :
    HasSum (fun p => rhsTerm α (fourier e) (fourier W) p (k - p))
      (fourier (fun x => -(fderiv ℝ W x (V x))) k) := by
  have h₁ : Continuous (fun x => (V x).1) := hv.fst
  have h₂ : Continuous (fun x => (V x).2) := hv.snd
  have d₁ := Decay.smooth_periodic_deriv hW (1,0)
  have d₂ := Decay.smooth_periodic_deriv hW (0,1)
  simp_rw [fun x => EnergyUnique.gradient_components (fderiv ℝ W x) (V x)]
  rw [Interaction.fourier_neg, FourierDeriv.fourier_add
    (f := fun x => (V x).1 * fderiv ℝ W x (1,0))
    (g := fun x => (V x).2 * fderiv ℝ W x (0,1))
    (h₁.mul d₁.1.continuous) (h₂.mul d₂.1.continuous)]
  exact ((component h₁ d₁ k).add (component h₂ d₂ k)).neg.congr_fun (fun p => split hW hl p _)

theorem summable (he : Continuous e) (hW : SmoothPeriodic W)
    (hv : Continuous V) (hl : VelocityLaw α e V) :
    Summable (DriftSum.term α (fourier e) (fourier W)) := by
  have h₁ : Continuous (fun x => (V x).1) := hv.fst
  have h₂ : Continuous (fun x => (V x).2) := hv.snd
  have d₁ := Decay.smooth_periodic_deriv hW (1,0)
  have d₂ := Decay.smooth_periodic_deriv hW (0,1)
  have hs := (Parseval.parseval he).summable
  have ha := triple hs (Parseval.parseval h₁).summable (Synthesis.moments d₁).summable
  have hb := triple hs (Parseval.parseval h₂).summable (Synthesis.moments d₂).summable
  refine (ha.add hb).neg.congr ?_
  rintro ⟨k,p⟩
  simp only [DriftSum.term, split hW hl, mul_neg, mul_add]

end GsqgSingular.CrossDrift
