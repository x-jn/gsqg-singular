/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldWindow

@[expose] public section

/-!
# The regularized velocity in a fixed plateau margin

The first two orders give a simultaneous comparison in value and
derivative for local L² errors. There is no factor of the size of the
window in front of that error.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open PV
open PV.Convolution (correction correction_smooth correction_derivative
  correction_derivative_zero correction_derivative_mass exteriorVelocity exterior_smooth
  exterior_fderiv component)

variable {α A B C R ε : ℝ} {x : Point} {f g : Field} {S : Set Point}
  {E : Type} [NormedAddCommGroup E] {K : Point → E}

def small : ℝ := 1/32

theorem small_pos : 0 < small := by norm_num [small]

abbrev identityMap := ContinuousLinearMap.id ℝ Point

theorem identity_radius (z : Point) : radius (identityMap z) = radius z := rfl

def localK (α : ℝ) (i : Bool) : Field := correction α 1 small identityMap i

def safe (α : ℝ) (f : Field) : Point → Point := exteriorVelocity α small identityMap f

structure TailKernel (α C : ℝ) (K : Point → E) : Prop where
  integrable : Integrable K
  mass : (∫ z, ‖K z‖) ≤ C
  bound : ∀ z, ‖K z‖ ≤ C
  power : ∀ z, 1 ≤ radius z → ‖K z‖ ≤ C * radius z ^ (-1-α)

theorem TailKernel.of_eq_norm {F : Type} [NormedAddCommGroup F] {J : Point → F}
    (h : TailKernel α C K) (hc : Continuous J) (he : ∀ z, ‖J z‖ = ‖K z‖) :
    TailKernel α C J := by
  refine ⟨h.integrable.mono hc.aestronglyMeasurable (Eventually.of_forall fun z => (he z).le),
    ?_,fun z => (he z).le.trans (h.bound z),fun z hz => (he z).le.trans (h.power z hz)⟩
  simp_rw [he]
  exact h.mass

theorem localK_bound (ha : 1 < α) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, TailKernel α C (iteratedFDeriv ℝ n (localK α i)) := by
  obtain ⟨B,hB,h⟩ := correction_derivative ha n
  obtain ⟨D,hD,hj⟩ := correction_derivative_mass ha n
  have hα : 1 < α + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr := div_pos small_pos (show (0:ℝ) < 4 by norm_num)
  let t := (-1:ℝ) - (α+n)
  let L := B * (small/4)^t
  let M := D * farMass (α+n) (small/4)
  have hl : 0 < L := mul_pos hB (Real.rpow_pos_of_pos hr _)
  have hm : 0 < M := mul_pos hD (farMass_pos hα hr)
  refine ⟨B+L+M,by positivity,fun i => ?_⟩
  obtain ⟨hi,hM⟩ := hj _ small_pos _ identity_radius i
  have hb := h _ small_pos _ identity_radius i
  refine ⟨hi,hM.trans (by change M ≤ _; linarith),fun z => ?_,fun z hz => ?_⟩
  · by_cases hz : radius z < small/2
    · rw [localK,correction_derivative_zero α small_pos identity_radius i n hz,norm_zero]
      positivity
    have hmin : small/4 ≤ radius z := by linarith [small_pos]
    refine (hb z (hr.trans_le hmin)).trans ?_
    have ht : t ≤ 0 := by unfold t; linarith
    have hh : B * radius z ^ t ≤ L :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hmin ht) hB.le
    exact hh.trans (by linarith)
  · refine (hb z (zero_lt_one.trans_le hz)).trans ?_
    exact mul_le_mul (by linarith : B ≤ B+L+M)
      (Real.rpow_le_rpow_of_exponent_le hz (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Real.rpow_nonneg (radius_nonneg _) _) (by positivity)

theorem kernels (ha : 1 < α) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ i,
      TailKernel α B (localK α i) ∧ TailKernel α C (fderiv ℝ (localK α i)) := by
  obtain ⟨B,hB,h⟩ := localK_bound ha 0
  obtain ⟨C,hC,k⟩ := localK_bound ha 1
  refine ⟨B,C,hB,hC,fun i => ?_⟩
  have hs : ContDiff ℝ ∞ (localK α i) := correction_smooth α 1 small_pos identity_radius i
  exact ⟨(h i).of_eq_norm hs.continuous (fun _ => norm_iteratedFDeriv_zero.symm),
    (k i).of_eq_norm (hs.continuous_fderiv (by simp))
      (fun _ => (norm_iteratedFDeriv_one _).symm)⟩

theorem Window.kernel [NormedSpace ℝ E]
    (w : Window A R ε f g S x) (ha : 1 < α) (hR : 1 ≤ R)
    (h : TailKernel α C K) :
    ‖applyKernel K f x - applyKernel K g x‖ ≤ C * (2*ε + 2*A*farMass α R) := by
  have hε := w.tolerance
  have hC := (norm_nonneg _).trans (h.bound 0)
  refine (w.compare ha h.integrable h.bound hC (fun z hz =>
    h.power z (hR.trans hz.le))).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h.mass le_rfl) hε.le)
    le_rfl).trans_eq (by ring)

theorem safe_component (α : ℝ) (f : Field) (i : Bool) (x : Point) :
    component i (safe α f x) = applyKernel (localK α i) f x := by
  rw [applyKernel, ← (reflect_preserving x).integral_comp' (fun y => f y • localK α i (x-y))]
  have ht (z : Point) : reflect x z = x-z := rfl
  cases i <;> simp [safe,localK,exteriorVelocity,component,ht,mul_comm]

theorem safe_derivative (ha : 1 < α) (hf : Measurable f) (hA : ∀ z, |f z| ≤ A)
    (i : Bool) (x : Point) :
    fderiv ℝ (fun y => component i (safe α f y)) x =
      applyKernel (fderiv ℝ (localK α i)) f x := by
  obtain ⟨_,_,_,_,h⟩ := kernels ha
  have hi := kernel_integrable (h i).2.integrable hf hA x
  apply ContinuousLinearMap.ext
  intro v
  rw [safe,exterior_fderiv ha small_pos identity_radius hf hA,
    applyKernel,ContinuousLinearMap.integral_apply hi]
  rfl

theorem safe_smooth (ha : 1 < α) (hf : Measurable f) (hA : ∀ z, |f z| ≤ A) :
    ContDiff ℝ ∞ (safe α f) :=
  exterior_smooth ha small_pos identity_radius hf hA

/-- Uniform comparison of the regularized field and its Jacobian. -/
theorem safe_estimate (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A R ε f g S x}, Window A R ε f g S x → 1 ≤ R →
      ‖safe α f x - safe α g x‖ ≤ C * (2*ε + 2*A*farMass α R) ∧
      ‖fderiv ℝ (safe α f) x - fderiv ℝ (safe α g) x‖ ≤ C * (2*ε + 2*A*farMass α R) := by
  obtain ⟨B,C,hB,hC,h⟩ := kernels ha
  refine ⟨B+C,by positivity,fun {A R ε f g S x} w hR => ?_⟩
  let t := 2*ε + 2*A*farMass α R
  have ht : 0 < t := by
    have := w.tolerance
    have := w.nonneg
    have := farMass_pos ha w.positive
    unfold t
    positivity
  have h₀ (i : Bool) :
      ‖component i (safe α f x) - component i (safe α g x)‖ ≤ (B+C)*t := by
    rw [safe_component,safe_component]
    exact (w.kernel ha hR (h i).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) ht.le)
  have h₁ (i : Bool) :
      ‖fderiv ℝ (fun z => component i (safe α f z)) x -
        fderiv ℝ (fun z => component i (safe α g z)) x‖ ≤ (B+C)*t := by
    rw [safe_derivative ha w.measurable_f w.left,safe_derivative ha w.measurable_g w.right]
    exact (w.kernel ha hR (h i).2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) ht.le)
  constructor
  · rw [Prod.norm_def]
    exact max_le (h₀ false) (h₀ true)
  · refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ (B+C)*t by positivity) (fun v => ?_)
    have hk (i : Bool) := ContinuousLinearMap.le_of_opNorm_le _ (h₁ i) v
    have hf := ((safe_smooth ha w.measurable_f w.left).differentiable (by simp) x).hasFDerivAt
    have hg := ((safe_smooth ha w.measurable_g w.right).differentiable (by simp) x).hasFDerivAt
    have hfst := hk false
    have hsnd := hk true
    simp only [component, Bool.false_eq_true, ite_false, ite_true] at hfst hsnd
    rw [hf.fst.fderiv,hg.fst.fderiv] at hfst
    rw [hf.snd.fderiv,hg.snd.fderiv] at hsnd
    rw [Prod.norm_def]
    exact max_le hfst hsnd

end GsqgSingular.OldField
end
