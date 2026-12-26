/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyActual
public import GsqgSingular.GlobalEnergyApprox

@[expose] public section

/-!
# Continuous extension of the cutoff operator to finite jets

The absolute first moment controls convergence on C¹ inputs. Higher
derivatives are then passed through the integral by uniform limits of
Fréchet derivatives, without using an additional derivative of the input.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy.Cut
open PV.Convolution

variable {f g K χ : Field} {F : ℕ → Field} {A C α B : ℝ} {n : ℕ}

private theorem difference (hf : FinReg 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ x, |f x| ≤ A) (h₁ : ∀ i x, |step 1 i f x| ≤ A) (x z : Point) :
    |f (x-z) - f x| ≤ (2*A) * modulus 1 z := by
  rcases le_total (PV.radius z / 1) 1 with hz | hz
  · rw [modulus, min_eq_left hz]
    have hx (y : Point) : 1 * |fderiv ℝ f y (1,0)| ≤ A := by
      simpa only [step_apply, axis, one_mul] using h₁ false y
    have hy (y : Point) : 1 * |fderiv ℝ f y (0,1)| ≤ A := by
      simpa only [step_apply, axis, one_mul] using h₁ true y
    have ht := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.diff one_pos y) (fun y _ => PV.fderiv_scale one_pos hA hx hy y)
      (mem_univ x) (mem_univ (x-z))
    rw [Real.norm_eq_abs, sub_right_comm, sub_self, zero_sub, norm_neg, div_one] at ht
    rw [div_one]
    exact ht.trans (mul_le_mul_of_nonneg_left (PV.norm_le_radius z) (by positivity))
  · rw [modulus, min_eq_right hz, mul_one, two_mul]
    exact (abs_sub _ _).trans (add_le_add (h₀ _) (h₀ _))

private theorem bound (hf : FinReg 1 f) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ x, |f x| ≤ A) ∧ (∀ i x, |step 1 i f x| ≤ A) := by
  obtain ⟨a,ha,ha'⟩ := periodic_bound hf.cont hf.2
  obtain ⟨b,_,hb⟩ := periodic_bound (hf.step_reg 1 false).cont (hf.step_reg 1 false).2
  obtain ⟨c,_,hc⟩ := periodic_bound (hf.step_reg 1 true).cont (hf.step_reg 1 true).2
  simp only [Real.norm_eq_abs] at ha' hb hc
  refine ⟨max a (max b c), ha.trans (le_max_left _ _),
    fun x => (ha' x).trans (le_max_left _ _), ?_⟩
  intro i x
  cases i
  · exact (hb x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hc x).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem integrable (hK : Bound K 1 C) (hf : FinReg 1 f) (x : Point) :
    Integrable (fun z => K z * (f (x-z) - f x)) := by
  obtain ⟨a,ha,h₀,h₁⟩ := bound hf
  have hm : Measurable (fun z => K z * (f (x-z) - f x)) :=
    hK.measurable.mul ((hf.cont.comp (continuous_const.sub continuous_id)).measurable.sub
      measurable_const)
  refine (hK.integrable.const_mul (2*a)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (difference hf ha h₀ h₁ x z)
    (abs_nonneg _)).trans_eq (by unfold PV.Convolution.envelope; ring)

theorem action_sub (hK : Bound K 1 C) (hf : FinReg 1 f) (hg : FinReg 1 g) :
    action K (f-g) = action K f - action K g := by
  funext x
  rw [Pi.sub_apply]
  unfold action
  rw [← integral_sub (integrable hK hf x) (integrable hK hg x)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply]
  ring


private theorem linf_finite (hK : Bound K 1 C) (hf : FinReg 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ x, |f x| ≤ A) (h₁ : ∀ i x, |step 1 i f x| ≤ A) (x : Point) :
    |action K f x| ≤ 2 * C * A := by
  rw [action, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.const_mul (2*A))
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (difference hf hA h₀ h₁ x z)
      (abs_nonneg _)).trans_eq (by unfold PV.Convolution.envelope; ring)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hK.mass (by positivity : 0 ≤ 2*A)).trans_eq (by ring)

theorem uniform_action (hK : Bound K 1 C) (h : Approx 1 F f) :
    Uniform (fun l => action K (F l)) (action K f) := by
  have hC := hK.nonneg one_pos
  refine ⟨fun l => regular one_pos hK (h.uniform.1 l), Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  let a := ε / (2*C+1)
  have ha : 0 < a := by unfold a; positivity
  have hlt : 2*C*a < ε := by
    unfold a
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have hd : ∀ᶠ l in atTop, ∀ i x, dist (step 1 i f x) (step 1 i (F l) x) < a :=
    (eventually_all).mpr fun i =>
      Metric.tendstoUniformly_iff.mp (h.step_approx i).uniform.2 a ha
  filter_upwards [Metric.tendstoUniformly_iff.mp h.uniform.2 a ha, hd] with l hl hd'
  intro x
  have hh := FinReg.of_smooth (h.uniform.1 l) 1
  rw [Real.dist_eq, ← Pi.sub_apply, ← action_sub hK h.1 hh]
  apply lt_of_le_of_lt (linf_finite hK (h.1.sub hh) ha.le ?_ ?_ x) hlt
  · intro y
    simpa only [Pi.sub_apply, Real.dist_eq] using (hl y).le
  · intro i y
    have he := h.1.sub_jet (w := [i]) hh 1 le_rfl
    change step 1 i (f - F l) = step 1 i f - step 1 i (F l) at he
    rw [he, Pi.sub_apply, ← Real.dist_eq]
    exact (hd' i y).le

theorem approx_action (hK : Bound K 1 C) (h : Approx (n+1) F f) :
    Approx n (fun l => action K (F l)) (action K f) := by
  induction n generalizing F f with
  | zero =>
    have hu := uniform_action hK h
    refine ⟨hu.reg, fun w hw => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    exact hu
  | succ n ih =>
    refine Approx.succ (uniform_action hK (h.mono (by omega))) ?_
    intro i
    have hc (l : ℕ) := commute one_pos hK (h.uniform.1 l) i
    simp_rw [hc]
    exact ⟨_, ih (h.step_approx i)⟩

theorem approx_law (ha : 1 < α) (hb : α < 2) (hχ : Valid B χ)
    (h : Approx (n+1) F f) (i : Bool) :
    Approx n (fun l => law α 1 χ i (F l)) (law α 1 χ i f) :=
  approx_action (scaled_bound ha hb one_pos hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 i) h

end GsqgSingular.GlobalEnergy.Cut
