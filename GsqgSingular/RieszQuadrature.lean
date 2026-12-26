/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszCount

@[expose] public section

/-!
# The two physical quadratures of a growing scalar mode
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff ComplexConjugate Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump)
open GraphKernel (phase)

variable {α R ε k h L δ a : ℝ} {φ : ℝ → ℝ} {F : ℝ → ℂ} {n : ℤ}

def rotateProfile (F : ℝ → ℂ) (z : ℝ) := Complex.I * F z

theorem spectralIdentity.rotate (hF : spectralIdentity φ α L k h F) :
    spectralIdentity φ α L k h (rotateProfile F) := by
  intro z
  have he : profileMode α L k (rotateProfile F) z = Complex.I * profileMode α L k F z := by
    rw [profileMode,profileMode,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun _ => ?_)
    unfold rotateProfile
    ring
  rw [he,rotateProfile]
  linear_combination Complex.I * hF z

theorem rotated_odd (hδ : 0 < δ) (hr : ∀ y, F (-y) = conj (F y))
    (α h t : ℝ) (n : ℤ) : Function.Odd (perturbation α δ h n (rotateProfile F) t) := by
  intro z
  have he : phase (-(n*z.1)) * rotateProfile F (-(z.2/δ)) =
      -conj (phase (n*z.1) * rotateProfile F (z.2/δ)) := by
    rw [GraphKernel.phase_neg,rotateProfile,hr,rotateProfile,map_mul,map_mul,Complex.conj_I]
    ring
  simp only [perturbation,Pi.smul_apply,smul_eq_mul,angular_eq hδ,Prod.fst_neg,Prod.snd_neg,
    neg_div,mul_neg,he,Complex.neg_re,Complex.conj_re]

theorem rotated_value (hδ : 0 < δ) (hn : n ≠ 0) (F : ℝ → ℂ) (α h t y : ℝ) :
    perturbation α δ h n (rotateProfile F) t (-π/2/n,y) =
      perturbation α δ h n F t (0,y) := by
  have he : phase (n*(-π/2/n)) = -Complex.I := by
    rw [show (n:ℝ)*(-π/2/n) = -π/2 by field_simp,phase]
    push_cast
    exact Complex.exp_neg_pi_div_two_mul_I
  have hz : phase 0 = 1 := by simp [phase]
  have hh (y : ℝ) : -Complex.I * rotateProfile F y = F y := by
    rw [rotateProfile,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  simp only [perturbation,Pi.smul_apply,smul_eq_mul,angular_eq hδ,he,hh,one_mul,mul_zero,hz]

theorem PhysicalMode.quadratures (H : PhysicalMode φ α L δ ε n a)
    (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Bump ε φ) :
    let h := δ*n*a
    let b := steadyScalar φ α L δ
    let u := steadyVelocity φ α L δ
    ∃ F : ℝ → ℂ,
      let w := perturbation α δ h n F
      let w' := perturbation α δ h n (rotateProfile F)
      Linearized α b u w (perturbationVelocity α δ h n F) ∧
      LinearizedScalar α b u w' (perturbationVelocity α δ h n (rotateProfile F)) ∧
      (∀ t : ℝ, Function.Odd (w' t)) ∧
      (∀ t : ℝ, w t ≠ 0 ∧ w' t ≠ 0) ∧
      (∃ z, Tendsto (fun t => |w t z|) atTop atTop) ∧
      (∃ z, Tendsto (fun t => |w' t z|) atTop atTop) := by
  intro h b u
  obtain ⟨e,hc,hr,hg,hl,z,_,A,hA,he,ht⟩ := H
  let F := graphDensity φ L e
  have hp := graphDensity_periodic φ L e
  have hd := graphDensity_smooth hL s.thin p (graphProduct_smooth p hc)
  have hs := graphDensity_symmetry hL s.thin p hr
  refine ⟨F,hl,linearized_scalar_solution ha hu hL hδ hper hn s.thin p
    (fun z => congrArg (Complex.I * ·) (hp z)) (contDiff_const.mul hd)
    (hg.spectral hL s.thin p).rotate,fun t => rotated_odd hδ hs _ _ _ _,?_,
    ⟨_,ht⟩,⟨(-π/2/n,δ*z),?_⟩⟩
  · intro t
    have hw : perturbation α δ h n F t (0,δ*z) ≠ 0 :=
      (he t).trans_ne (mul_ne_zero (exp_pos _).ne' hA)
    have hw' := (rotated_value hδ hn F α h t (δ*z)).trans_ne hw
    exact ⟨fun h => hw (congrFun h _),fun h => hw' (congrFun h _)⟩
  simp_rw [rotated_value hδ hn]
  exact ht

end GsqgSingular.Riesz
