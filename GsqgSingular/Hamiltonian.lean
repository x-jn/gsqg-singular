/- Jianuo Xu. CC BY 4.0.
   The frequency-by-frequency time differentiation argument below adapts
   Gsqg/JointSmooth.lean by Jianuo Xu (x-jn/gsqg-blowup, CC BY 4.0,
   commit 5315524442723829cee65b04dccfa85617ac1f0a). -/
module

public import GsqgSingular.EnergyUnique
public import GsqgSingular.JointSmooth

@[expose] public section

/-!
# The conserved Hamiltonian for the periodic singular equation

The symmetric pairing uses normalized area. Its Fourier series is certified
by a `HasSum` statement. All time derivatives are taken on an actual closed
solution slab and the final identity holds at both endpoints.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff ComplexConjugate ENNReal
namespace GsqgSingular

/-- Real bilinear Parseval identity on the angular cell. -/
theorem Parseval.bilinear {f g : Field} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun k => (fourier f k * conj (fourier g k)).re)
      (mean (fun x => f x * g x)) := by
  have hfg : Continuous (fun x => f x + g x) := hf.add hg
  have ha := (((parseval hfg).sub (parseval hf)).sub (parseval hg)).mul_left (1 / 2 : ℝ)
  have hi {v : Field} (hv : Continuous v) : IntegrableOn (fun x => v x ^ 2) cell :=
    (hv.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact
  have hi₁ : IntegrableOn (fun x => (f x + g x) ^ 2 - f x ^ 2) cell :=
    (hi hfg).sub (hi hf)
  have he : mean (fun x => f x * g x) =
      1 / 2 * ((((2 * π) ^ 2)⁻¹ * ∫ x in cell, (f x + g x)^2) -
        (((2 * π) ^ 2)⁻¹ * ∫ x in cell, f x ^ 2) -
        (((2 * π) ^ 2)⁻¹ * ∫ x in cell, g x ^ 2)) := by
    rw [mean, ← mul_sub, ← mul_sub, ← integral_sub (hi hfg) (hi hf),
      ← integral_sub hi₁ (hi hg), mul_left_comm (1 / 2 : ℝ), ← integral_const_mul (1 / 2 : ℝ)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [he]
  apply ha.congr_fun
  intro k
  simp only [FourierDeriv.fourier_add hf hg, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Half the average pairing with the mean-zero stream function. -/
def hamiltonian (α : ℝ) (f : Field) : ℝ :=
  1 / 2 * mean (fun x => f x * Synthesis.potential α f x)

namespace Hamiltonian

open Synthesis UniformDecay FourierDeriv EnergyUnique

variable {α S t : ℝ} {f g : Field} {θ : Path} {u : Velocity}

/-- The stream function operator is symmetric on smooth periodic fields. -/
theorem symmetric (hα : α ≤ 2) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    (∫ x in cell, f x * potential α g x) = ∫ x in cell, potential α f x * g x := by
  have h₁ := Parseval.bilinear hf.1.continuous (potential_regular hα hg).1.continuous
  have h₂ := Parseval.bilinear (potential_regular hα hf).1.continuous hg.1.continuous
  apply mul_left_cancel₀ (show ((2 * π) ^ 2)⁻¹ ≠ (0 : ℝ) by positivity)
  apply h₁.unique
  apply h₂.congr_fun
  intro k
  rw [potential_law hα hg, potential_law hα hf, map_mul, Complex.conj_ofReal]
  congr 1
  ring

/-- Spectral representation, including the zero-mode convention. -/
theorem series (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    HasSum (fun k => 1 / 2 * (symbol α k * ‖fourier f k‖ ^ 2)) (hamiltonian α f) := by
  apply ((Parseval.bilinear hf.1.continuous
    (potential_regular hα hf).1.continuous).mul_left (1 / 2 : ℝ)).congr_fun
  intro k
  rw [potential_law hα hf, map_mul, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem symbol_pos (α : ℝ) {k : Mode} (hk : k ≠ 0) : 0 < symbol α k := by
  rw [symbol, ite_eq_right hk]
  apply Real.rpow_pos_of_pos
  by_cases h : k.1 = 0
  · have h' : k.2 ≠ 0 := fun e => hk (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h'))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h)) (sq_nonneg _)

private theorem term_nonneg (α : ℝ) (f : Field) (k : Mode) :
    0 ≤ 1 / 2 * (symbol α k * ‖fourier f k‖ ^ 2) := by
  by_cases hk : k = 0
  · simp [hk, symbol]
  exact mul_nonneg (by norm_num) (mul_nonneg (symbol_pos α hk).le (sq_nonneg _))

theorem nonneg (hα : α ≤ 2) (hf : SmoothPeriodic f) : 0 ≤ hamiltonian α f :=
  HasSum.nonneg (term_nonneg α f) (series hα hf)

/-- On mean-zero fields the Hamiltonian vanishes only at the zero field. -/
theorem positive (hα : α ≤ 2) (hf : SmoothPeriodic f) (hm : mean f = 0) (hne : f ≠ 0) :
    0 < hamiltonian α f := by
  by_contra! h
  apply hne
  apply FourierUnique.fourier_injective hf.1.continuous continuous_const hf.2 (fun _ _ => rfl)
  intro k
  change fourier f k = fourier (0 : Field) k
  rw [show fourier (0 : Field) k = 0 by simp [fourier]]
  by_cases hk : k = 0
  · simp [hk, FourierUnique.fourier_zero, hm]
  have hs := series hα hf
  have he := hs.summable.le_tsum k (fun j _ => term_nonneg α f j)
  rw [hs.tsum_eq] at he
  by_contra hz
  have hp := symbol_pos α hk
  have hn := norm_pos_iff.mpr hz
  exact (not_lt_of_ge (he.trans h)) (by positivity)

/-- The one-sided time derivative commutes with the potential. The proof
first differentiates a single coefficient, then uses Fourier uniqueness. -/
theorem time_potential (hα : α ≤ 2) (h : Regular S θ) (ht : t ∈ Icc 0 S) :
    time S (fun r => potential α (θ r)) t = potential α (time S θ t) := by
  have hp := JointSmooth.potential_regular hα h
  have h₁ := hp.time_reg.slice ht
  have h₂ := potential_regular hα (h.time_reg.slice ht)
  apply FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2
  intro k
  rw [potential_law hα (h.time_reg.slice ht)]
  have d₁ := hp.coeff_deriv k ht
  have d₂ : HasDerivWithinAt (fun r => fourier (potential α (θ r)) k)
      ((symbol α k : ℂ) * fourier (time S θ t) k) (Icc 0 S) t :=
    ((h.coeff_deriv k ht).const_mul (symbol α k : ℂ)).congr_of_mem
      (fun r hr => potential_law hα (h.slice hr) k) ht
  have hu := uniqueDiffOn_Icc h.positive t ht
  exact (d₁.derivWithin hu).symm.trans (d₂.derivWithin hu)

/-- Integrated directional derivative along a periodic divergence-free field. -/
theorem integral_transport {v : Point → Point} (hf : SmoothPeriodic f)
    (hv : ContDiff ℝ 1 v) (hp : Periodic v) (hd : divergence v = 0) :
    (∫ x in cell, fderiv ℝ f x (v x)) = 0 := by
  let w := fun x => (f x * (v x).1, f x * (v x).2)
  have hc : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hw : ContDiff ℝ 1 w := (hc.mul hv.fst).prodMk (hc.mul hv.snd)
  have hw' : Periodic w := by intro x k; simp only [w, hf.2 x k, hp x k]
  rw [← integral_divergence hw hw']
  apply integral_congr_ae
  filter_upwards with x
  have hz := congrFun hd x
  change fderiv ℝ (fun z => (v z).1) x (1,0) +
    fderiv ℝ (fun z => (v z).2) x (0,1) = 0 at hz
  have hd' := hc.differentiable (by simp) x
  unfold divergence w
  rw [gradient_components _ (v x), fderiv_fun_mul hd' (hv.fst.differentiable (by simp) x),
    fderiv_fun_mul hd' (hv.snd.differentiable (by simp) x)]
  change _ = (f x * fderiv ℝ (fun z => (v z).1) x (1,0) +
    (v x).1 * fderiv ℝ f x (1,0)) + (f x * fderiv ℝ (fun z => (v z).2) x (0,1) +
    (v x).2 * fderiv ℝ f x (0,1))
  linarith only [congrArg (fun a => f x * a) hz]

/-- Pointwise tangency of the velocity to the stream-function contours. -/
theorem tangent (hα : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (x : Point) :
    fderiv ℝ (potential α (θ t)) x (u t x) = 0 := by
  rw [velocity_eq_rotatedGradient hα (Lifetime.slice h ht) (velocity_slice h ht).continuous
    (h.velocityPeriodic t ht) (h.law t ht), gradient_components]
  simp only [rotatedGradient]
  ring

/-- The stream function annihilates the time derivative of the scalar. -/
theorem pairing_zero (hα : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    (∫ x in cell, time S θ t x * potential α (θ t) x) = 0 := by
  have hf := Lifetime.slice h ht
  have hg := potential_regular hα hf
  have he : SmoothPeriodic (fun x => θ t x * potential α (θ t) x) :=
    ⟨hf.1.mul hg.1, by intro x k; simp only [hf.2 x k, hg.2 x k]⟩
  have hz := integral_transport he (velocity_slice h ht) (h.velocityPeriodic t ht)
    (solution_divergence_free h ht)
  rw [← neg_zero, ← hz, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have ht' : time S θ t x = -(fderiv ℝ (θ t) x (u t x)) :=
    (h.transport t ht x).derivWithin (uniqueDiffOn_Icc h.positive t ht)
  rw [ht', fderiv_fun_mul (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)]
  change _ = -(θ t x * fderiv ℝ (potential α (θ t)) x (u t x) +
    potential α (θ t) x * fderiv ℝ (θ t) x (u t x))
  rw [tangent hα h ht x]
  ring

private theorem real_derivative (hα : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => ∫ x in cell, θ s x * potential α (θ s) x) 0 t := by
  have hθ : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  let ψ : Path := fun s => potential α (θ s)
  have hψ : Regular S ψ := JointSmooth.potential_regular hα hθ
  let F : Path := fun s x => θ s x * ψ s x
  let D : Path := fun s x => time S θ s x * ψ s x + θ s x * time S ψ s x
  have hF : ContinuousOn F.uncurry (Icc 0 S ×ˢ cell) :=
    (hθ.smooth.continuousOn.mul hψ.smooth.continuousOn).mono
      (prod_mono_right (subset_univ _))
  have hD : ContinuousOn D.uncurry (Icc 0 S ×ˢ cell) :=
    ((hθ.time_reg.smooth.continuousOn.mul hψ.smooth.continuousOn).add
      (hθ.smooth.continuousOn.mul hψ.time_reg.smooth.continuousOn)).mono
        (prod_mono_right (subset_univ _))
  have hd : ∀ s ∈ Ioo 0 S, ∀ x ∈ cell, HasDerivAt (fun r => F r x) (D s x) s := by
    intro s hs x _
    have h₁ := (hθ.time_deriv (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h₂ := (hψ.time_deriv (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact h₁.mul h₂
  apply (deriv_integral hF hD hd ht).congr_deriv
  have ht' := Ioo_subset_Icc_self ht
  have hi₁ : IntegrableOn (fun x => time S θ t x * ψ t x) cell := ((hθ.time_reg.slice ht').1.continuous.mul
    (hψ.slice ht').1.continuous).continuousOn.integrableOn_compact Gradient.cell_compact
  have hi₂ : IntegrableOn (fun x => θ t x * time S ψ t x) cell := ((hθ.slice ht').1.continuous.mul
    (hψ.time_reg.slice ht').1.continuous).continuousOn.integrableOn_compact Gradient.cell_compact
  unfold D
  rw [integral_add hi₁ hi₂]
  unfold ψ
  rw [time_potential hα hθ ht', symmetric hα (hθ.slice ht') (hθ.time_reg.slice ht')]
  simp_rw [mul_comm (potential α (θ t) _) (time S θ t _), pairing_zero hα h ht', add_zero]

/-- Conservation from the stated velocity law and transport equation,
with no a priori assumption on the kinetic energy. -/
theorem conserved (hα : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    hamiltonian α (θ t) = hamiltonian α f := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, h.initial]
  have hθ : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have hψ := JointSmooth.potential_regular hα hθ
  let E := fun s => ∫ x in cell, θ s x * potential α (θ s) x
  have hc : ContinuousOn E (Icc 0 S) :=
    continuous_integral (F := fun s x => θ s x * potential α (θ s) x)
      ((h.smooth.continuousOn.mul hψ.smooth.continuousOn).mono
        (prod_mono_right (subset_univ _)))
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hp
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun r hr => real_derivative hα h ⟨hr.1, hr.2.trans_le ht.2⟩)
  have heq : E t = E 0 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hp.ne'))
  unfold E at heq
  rw [h.initial] at heq
  unfold hamiltonian mean
  rw [heq]

theorem maximal (hα : α ≤ 2) (h : Maximal α f θ u) (ht : 0 ≤ t)
    (ht' : ENNReal.ofReal t < lifetime α f) :
    hamiltonian α (θ t) = hamiltonian α f := by
  obtain ⟨b, htb, hb⟩ := Lifetime.lt_lifetime_iff.mp ht'
  exact conserved hα (h.solves b (ht.trans_lt htb) (h.extendible b hb)) ⟨ht, htb.le⟩

end Hamiltonian
end GsqgSingular
