/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierSmooth

@[expose] public section

/-!
# Absolute control of the velocity error

The amplitude expansion can be differentiated horizontally. In
particular, removing the exact error from the primitive corresponds to
an explicit, absolutely convergent correction to the graph velocity.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal.VerticalJet PacketBudget

variable {α ε R ρ B L Ω c ω r y : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {f : ℝ → ℂ} {Z F : Coeff}

theorem synth_dx_bound (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hF : ∀ j k, Regular ε (F j k)) (x y : ℝ) (j : ℕ) :
    ‖synth (dx F) j x y‖ ≤ ∑ k ∈ shell j, |(k:ℝ)|^1 * size ε 0 (F j k) := by
  rw [synth]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [dx,norm_mul,GraphKernel.norm_phase,one_mul,norm_mul,norm_mul,Complex.norm_I,
    one_mul,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,pow_one]
  exact mul_le_mul_of_nonneg_left ((hF j k).le_size h₀ hε y) (abs_nonneg _)

def errorDerivative (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) (n : ℕ) :=
  (r:ℂ)^(n+(p+1)) * synth (dx (form α ε ω φ p Z)) (n+(p+1)) x y


theorem WaveAt.differentiated_error (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)))
    (x : ℝ) (hy : y ∈ domain ε) :
    let U := errorDerivative α ε ω φ p Z r x y
    Summable (fun n => ‖U n‖) ∧
    HasDerivAt (fun t => truncationError α ε ω φ p Z r t y) (∑' n, U n) x ∧
    ∑' n, ‖U n‖ ≤ CQ 1 0 * r^2 * (r/L^(-40:ℝ))^(p-1) := by
  have hprob := h.probability
  obtain ⟨H,_,_,_,_,_,_,_,_,s,_,_,_,_,_,_,hw⟩ := w
  obtain ⟨hest,hs⟩ := hw r hr
  let F := form α ε ω φ p Z
  let A := remainderMass p ε ρ B r 1 0 F
  let U := fun n t => errorDerivative α ε ω φ p Z r t y n
  let G := fun (n : ℕ) t => correction α ε ω φ p Z r t y (n+(p+1))
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (G n) (U n t) t :=
    (synth_hasDerivAt F (n+(p+1)) t y).const_mul _
  have hF (j k) : 0 ≤ size ε 0 (F j k) := (s.potential H j k).size_nonneg H.small H.upper
  have hU (n : ℕ) (t : ℝ) : ‖U n t‖ ≤ A n := by
    unfold U errorDerivative
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_left (synth_dx_bound H.small H.upper (s.potential H) t y _)
      (pow_nonneg hr.1 _)).trans (min_mass hρ hr.1 hB hF 1 _)
  have hA : Summable A := (hest 1 0).2.2.1
  have hu : Summable (fun n => ‖U n x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hU n x) hA
  have hG : Summable (fun n => G n x) := (hs x y hy).2.1.summable
  exact ⟨hu,hasDerivAt_tsum hA hd hU hG x,
    (hu.tsum_le_tsum (fun n => hU n x) hA).trans (hest 1 0).2.2.2.1⟩


theorem WaveAt.velocity_error (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)))
    (x : ℝ) (hy : y ∈ domain ε) :
    DifferentiableAt ℝ (fun t => potentialChange α ω φ p Z r t y) x ∧
    |deriv (fun t => potentialChange α ω φ p Z r t y) x -
      L^(-40:ℝ)*r * deriv (fun t => displacement p Z t (x,y)) r| ≤
      CQ 1 0 * r^2 * (r/L^(-40:ℝ))^(p-1) := by
  have hprob := h.probability
  obtain ⟨hs,hd,hb⟩ := w.differentiated_error hρ hB hr x hy
  obtain ⟨H,hω,_,_,_,_,_,_,_,s,_,_,_,_,_,_,hw⟩ := w
  let V := bundle α ε ω φ p Z
  let g := fun t => displacement p V r (t,y)
  let e := fun t => (truncationError α ε ω φ p Z r t y).re
  have hg : HasDerivAt g (polynomial p (dx V) r x y).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x _ _ _ _ _)
  have he : HasDerivAt e (∑' n, errorDerivative α ε ω φ p Z r x y n).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd
  have hP : (fun t => potentialChange α ω φ p Z r t y) = g + e := by
    funext t
    have ht := (hw r hr).2 t y hy
    rw [Pi.add_apply]
    unfold e truncationError
    rw [ht.2.1.tsum_eq,Complex.sub_re,Complex.ofReal_re,add_comm]
    exact (sub_add_cancel _ _).symm

  have hx : L^(-40:ℝ)*r * deriv (fun t => displacement p Z t (x,y)) r = deriv g x := by
    apply mul_left_cancel₀ hω.ne'
    rw [← mul_assoc,← mul_assoc]
    exact s.truncated H r x hy
  rw [hP,hx]
  refine ⟨(hg.add he).differentiableAt,?_⟩
  rw [(hg.add he).deriv,hg.deriv,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans hb)

end GsqgSingular.Carrier
