/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelStrip

@[expose] public section

/-!
# The horizontal kernel for a separated vertical argument

For each complex vertical difference with real square at least 1/10, the
uncut kernel extends across every horizontal disc of radius 1/4. A fixed
integrable majorant holds on the entire disc, uniformly in its center.
-/

noncomputable section
open Set Real Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace GsqgSingular.PreparedYoung
open GraphKernel (greenConstant tail tailMass)

variable {α x : ℝ} {v z : ℂ}

def separated (v : ℂ) : Prop := 1/10 ≤ (v^2).re

def plane (α : ℝ) (v z : ℂ) : ℂ :=
  (greenConstant α : ℂ) * (z^2+v^2) ^ ((-α/2:ℝ):ℂ)

def row (α : ℝ) (v : ℂ) (x : ℝ) : ℂ := plane α v x

def envelope (α x : ℝ) : ℝ := 64 * greenConstant α * tail α 1 x

def massBound (α : ℝ) : ℝ := 64 * greenConstant α * tailMass α 1

theorem envelope_pos (ha : 1 < α) (hb : α < 2) (x : ℝ) : 0 < envelope α x := by
  have hc := GraphKernel.greenConstant_pos ha hb
  unfold envelope GraphKernel.tail
  positivity

theorem envelope_bound (ha : 1 < α) (hb : α < 2) (x : ℝ) :
    envelope α x ≤ 64 * greenConstant α := by
  have hc := GraphKernel.greenConstant_pos ha hb
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by linarith))

theorem massBound_pos (ha : 1 < α) (hb : α < 2) : 0 < massBound α := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have hp : 0 < α-1 := by linarith
  unfold massBound GraphKernel.tailMass
  positivity

theorem envelope_mass (ha : 1 < α) :
    Integrable (envelope α) ∧ (∫ x, envelope α x) = massBound α := by
  obtain ⟨hi,hm⟩ := GraphKernel.tail_mass ha zero_lt_one
  exact ⟨hi.const_mul _, by rw [massBound,← hm,← integral_const_mul]; rfl⟩

theorem row_real (α s x : ℝ) :
    row α s x = (GraphKernel.potential α (greenConstant α) x s : ℂ) :=
  GraphKernel.extension_restrict α (greenConstant α) x s

theorem square_lower (hv : separated v) (hz : z ∈ closedBall (x:ℂ) (1/4)) :
    ((max 1 ‖x‖)/8)^2 ≤ (z^2+v^2).re := by
  have he := mem_closedBall_iff_norm.mp hz
  have hx := (Complex.abs_re_le_norm _).trans he
  have hi := (Complex.abs_im_le_norm _).trans he
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hx hi
  have hx₂ : (z.re-x)^2 ≤ (1/4:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hi₂ : z.im^2 ≤ (1/4:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hr : (z^2+v^2).re = z.re^2 - z.im^2 + (v^2).re := by
    rw [Complex.add_re, pow_two z,Complex.mul_re]; ring
  rw [hr,div_pow,Real.norm_eq_abs]
  unfold separated at hv
  rcases le_total 1 |x| with h|h
  · rw [max_eq_right h,sq_abs]
    nlinarith only [hx₂,hi₂,hv,sq_nonneg z.re,sq_nonneg (2*z.re-x)]
  · rw [max_eq_left h]
    nlinarith only [hi₂,hv,sq_nonneg z.re]

theorem plane_bound (ha : 1 < α) (hb : α < 2)
    (hv : separated v) (hz : z ∈ closedBall (x:ℂ) (1/4)) :
    ‖plane α v z‖ ≤ envelope α x := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have hm : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity)
    ((square_lower hv hz).trans (Complex.re_le_norm _)) (by linarith : -α/2 ≤ 0)
  rw [← Real.rpow_natCast_mul (by positivity)] at hp
  norm_num only [Nat.cast_ofNat] at hp
  rw [show (2:ℝ)*(-α/2) = -α by ring,Real.div_rpow hm.le (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),div_inv_eq_mul] at hp
  have h8 : (8:ℝ)^α ≤ 64 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hb.le).trans_eq (by norm_num)
  rw [plane,norm_mul, Complex.norm_real,Real.norm_of_nonneg hc.le,Complex.norm_cpow_real]
  exact (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left h8 (by positivity))) hc.le).trans_eq
      (by unfold envelope GraphKernel.tail; ring)

theorem plane_holomorphic (α : ℝ) (hv : separated v) :
    ∃ U : Set ℂ, IsOpen U ∧ closedBall (x:ℂ) (1/4) ⊆ U ∧
      DifferentiableOn ℂ (plane α v) U := by
  refine ⟨{w | 0 < (w^2+v^2).re},isOpen_lt continuous_const (by fun_prop),?_,?_⟩
  · intro w hw
    exact lt_of_lt_of_le (by positivity) (square_lower hv hw)
  · intro w hw
    have hd : DifferentiableAt ℂ (fun z : ℂ => z^2 + v^2) w := by fun_prop
    exact ((hd.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul
      (greenConstant α:ℂ)).differentiableWithinAt

theorem restrict_deriv {f : ℂ → ℂ} (n : ℕ) (hf : AnalyticAt ℂ f (x:ℂ)) :
    iteratedDeriv n (fun t : ℝ => f t) x = iteratedDeriv n f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hder : AnalyticAt ℂ (iteratedDeriv n f) (x:ℂ) := by
      clear ih
      induction n with
      | zero => simpa
      | succ n h => rw [iteratedDeriv_succ]; exact h.deriv
    have he : iteratedDeriv n (fun t : ℝ => f t) =ᶠ[𝓝 x]
        fun t : ℝ => iteratedDeriv n f t := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hf.eventually_analyticAt]
        with t ht using ih ht
    rw [he.deriv_eq]
    exact hder.differentiableAt.hasDerivAt.comp_ofReal.deriv

theorem row_smooth (α : ℝ) (hv : separated v) : ContDiff ℝ ∞ (row α v) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨U,hop,hs,hd⟩ := plane_holomorphic (x:=t) α hv
  have h₁ : ContDiffAt ℂ ∞ (plane α v) t :=
    (hd.analyticAt (hop.mem_nhds (hs (mem_closedBall_self (by norm_num))))).contDiffAt
  have h₂ : ContDiffAt ℝ ∞ ((↑) : ℝ → ℂ) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact (h₁.restrict_scalars ℝ).comp t h₂

theorem row_bound (ha : 1 < α) (hb : α < 2) (hv : separated v) (x : ℝ) :
    ‖row α v x‖ ≤ envelope α x :=
  plane_bound ha hb hv (mem_closedBall_self (by norm_num))

theorem row_deriv (ha : 1 < α) (hb : α < 2) (hv : separated v) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (row α v) x‖ ≤ envelope α x * (4^n * n.factorial) := by
  obtain ⟨U,hop,hs,hd⟩ := plane_holomorphic (x:=x) α hv
  have he := hd.analyticAt (hop.mem_nhds (hs (mem_closedBall_self (by norm_num))))
  have hr := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/4) (hd.diffContOnCl_ball hs)
    (fun _ hw => plane_bound ha hb hv (sphere_subset_closedBall hw))
  unfold row
  rw [restrict_deriv n he]
  refine hr.trans_eq ?_
  rw [div_pow,one_pow,div_div_eq_mul_div,div_one]; ring

end GsqgSingular.PreparedYoung
