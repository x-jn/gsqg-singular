/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Hamiltonian

@[expose] public section

/-!
# The full complex Parseval pairing for real continuous functions

The area convention agrees with `mean`. Neither input needs to coincide
on opposite faces of the integration cell.
-/

noncomputable section
open scoped ComplexConjugate
namespace GsqgSingular.CrossFourier

/-- The product has an absolutely summable zero-mode convolution. -/
theorem product {e g : Field} (he : Continuous e) (hg : Continuous g) :
    HasSum (fun k => fourier e k * fourier g (-k)) (mean (fun x => e x * g x) : ℂ) := by
  let F := fun k => fourier e k * fourier g (-k)
  have hs : Summable F := by
    apply ((Parseval.parseval he).summable.add (Parseval.parseval hg).summable).of_norm_bounded
    intro k
    simp only [F, norm_mul, ← Synthesis.fourier_symmetric g k, Complex.norm_conj]
    nlinarith [sq_nonneg (‖fourier e k‖ - ‖fourier g k‖),
      sq_nonneg ‖fourier e k‖, sq_nonneg ‖fourier g k‖]
  have h := hs.hasSum.add ((Equiv.neg Mode).hasSum_iff.mpr hs.hasSum)
  have h' := (Complex.ofRealCLM.hasSum (Parseval.bilinear he hg)).mul_left (2 : ℂ)
  have hi : (∑' k, F k) + (∑' k, F k) = 2 * (mean (fun x => e x * g x) : ℂ) := by
    apply h.unique
    apply h'.congr_fun
    intro k
    change F k + F (-k) = 2 * ((fourier e k * conj (fourier g k)).re : ℂ)
    simp only [F, neg_neg, ← Synthesis.fourier_symmetric e k, ← Synthesis.fourier_symmetric g k]
    simpa only [map_mul, starRingEnd_self_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
      using Complex.add_conj (fourier e k * conj (fourier g k))
  rw [← two_mul] at hi
  rw [← mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from two_ne_zero) hi]
  exact hs.hasSum

end GsqgSingular.CrossFourier
