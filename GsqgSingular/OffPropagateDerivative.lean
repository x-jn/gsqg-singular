/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateDefs
public import GsqgSingular.ActualEnergy
public import GsqgSingular.RateSum

@[expose] public section

/-! # Exact derivative with a spatially smooth exterior drift -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

variable {α T t : ℝ} {g : Path} {V : Velocity}

/-- Derivative of one Sobolev energy on the physical slab. As in
Jianuo Xu, ActualEnergy, uniform summability on a single smooth slab
justifies termwise differentiation. No uniform estimate across rows
for the time derivative is required. -/
theorem energy_deriv_regular (hg : Regular T g) (m : ℕ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => hsEnergy m (fourier (g r)))
      (∑' k, 2 * hsWeight m k *
        (star (fourier (g t) k) * fourier (time T g t) k).re) (Icc 0 T) t := by
  obtain ⟨B, hB, hb⟩ := hg.bound (2 * m)
  obtain ⟨C, hC⟩ := hg.time_reg.envelope_bound 0
  refine deriv_tsum_closed (F := fun s k => hsWeight m k * ‖fourier (g s) k‖ ^ 2)
    (D := fun s k => 2 * hsWeight m k *
      (star (fourier (g s) k) * fourier (time T g s) k).re)
    (fun _ hs => Wiener.summable_hs (hg.slice hs) m) ?_
    ((hB.mul_right C).mul_left 2) ?_ ht
  · intro k s hs
    refine ((hg.coeff_deriv k hs).norm_sq.const_mul (hsWeight m k)).congr_deriv ?_
    rw [Complex.inner, Complex.star_def, mul_comm (fourier (time T g s) k)]
    ring
  · intro k s hs
    have hn : 0 ≤ hsWeight m k := Triad.weight_nonneg _ _
    have h₁ := (mul_le_mul_of_nonneg_right (Rate.weight_le m k) (norm_nonneg _)).trans
      (hb k s hs)
    have h₂ := (Decay.norm_fourier_le (time T g s) k).trans (hC s hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * hsWeight m k)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
    rw [norm_mul, norm_star, mul_assoc, ← mul_assoc (hsWeight m k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _)
      ((mul_nonneg hn (norm_nonneg _)).trans h₁)) (by norm_num)

/-- The sign convention agrees with the Fourier interaction in
the unforced problem. -/
theorem Advected.split_ode (h : Advected α T g V) (hu : α ≤ 2)
    (ht : t ∈ Icc 0 T) (k : Mode) :
    fourier (time T g t) k =
      rhs α (fourier (g t)) (fourier (g t)) k +
      fourier (fun x => -(fderiv ℝ (g t) x (V t x))) k := by
  obtain ⟨hv,_,he⟩ := h.2 t ht
  have hg := h.1.slice ht
  have hw := Synthesis.velocity_smooth hu hg
  have hd := hg.1.continuous_fderiv (by simp)
  have eq : time T g t = fun x =>
      -(fderiv ℝ (g t) x (Synthesis.velocity α (g t) x)) +
      -(fderiv ℝ (g t) x (V t x)) := by
    funext x
    change derivWithin (fun r => g r x) (Icc 0 T) t = _
    rw [(he x).derivWithin (uniqueDiffOn_Icc h.1.positive _ ht),map_add,neg_add]
  rw [eq,FourierDeriv.fourier_add
    (f := fun x => -(fderiv ℝ (g t) x (Synthesis.velocity α (g t) x)))
    (g := fun x => -(fderiv ℝ (g t) x (V t x)))
    (hd.clm_apply hw.continuous).neg (hd.clm_apply hv.continuous).neg,
    Interaction.fourier_transport hg hw (Synthesis.velocity_periodic _ _)
      (Synthesis.velocity_law hu hg)]

def driftTerm (m : ℕ) (g : Field) (v : Point → Point) (k : Mode) : ℝ :=
  2 * hsWeight m k * (star (fourier g k) *
    fourier (fun x => -(fderiv ℝ g x (v x))) k).re

def driftRate (m : ℕ) (g : Field) (v : Point → Point) : ℝ :=
  ∑' k, driftTerm m g v k

theorem driftTerm_summable (m : ℕ) {f : Field} (hf : SmoothPeriodic f) (v : Point → Point) :
    Summable (driftTerm m f v) := by
  let F : Field := fun x => -(fderiv ℝ f x (v x))
  refine (((Synthesis.moments hf (2*m)).mul_right (Decay.envelope 0 F)).mul_left 2).of_norm_bounded
    (fun k => ?_)
  have hn := Triad.weight_nonneg m k
  rw [driftTerm,Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * hsWeight m k)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  rw [norm_mul, norm_star, mul_assoc, ← mul_assoc (hsWeight m k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right (Rate.weight_le m k) (norm_nonneg _))
      (Decay.norm_fourier_le F k) (norm_nonneg _)
      (mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))) (by norm_num)

theorem Advected.hs_derivative (h : Advected α T g V) (hu : α ≤ 2)
    (m : ℕ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => hsEnergy m (fourier (g r)))
      (energyRate α m (fourier (g t)) + driftRate m (g t) (V t)) (Icc 0 T) t := by
  refine (energy_deriv_regular h.1 m ht).congr_deriv ?_
  have hg := h.1.slice ht
  unfold energyRate driftRate
  rw [← (summable_energyRate hu m (Synthesis.moments hg)).tsum_add
    (driftTerm_summable m hg (V t))]
  apply tsum_congr
  intro k
  simp only [h.split_ode hu ht, mul_add, Complex.add_re, driftTerm]

end GsqgSingular.OffCenter
