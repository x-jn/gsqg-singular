/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentBump
public import GsqgSingular.BareTangentJets

@[expose] public section

/-!
# Uniform bounds on the unit profile
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent
open PV.Convolution.Growth (Gevrey)
open Band (Bump b)

variable {φ : ℝ → ℝ} {e : ℝ}

theorem primitive_gevrey (hp : Bump e φ) (he : e ≤ 1/10) (hg : Gevrey univ φ) :
    Gevrey univ (Band.primitive φ) := by
  obtain ⟨_,A,B,hA,hB,h⟩ := Gevrey.mul isOpen_univ hg hg
  refine ⟨hp.primitive_smooth.contDiffOn,1+A,1+B,by positivity,by positivity,fun n x _ => ?_⟩
  cases n with
  | zero =>
    have hz := primitive_range hp he x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg hz.1]
    simpa [PV.Convolution.Growth.weight] using hz.2.trans (le_add_of_nonneg_right hA.le)
  | succ n =>
    have hd : deriv (Band.primitive φ) = φ*φ := funext fun x => by
      rw [(hp.primitive_deriv x).deriv, Pi.mul_apply,sq]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', hd,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hh : B^n ≤ (1+B)^(n+1) :=
      (pow_le_pow_left₀ hB.le (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) n).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    refine (h n x (mem_univ _)).trans ?_
    unfold PV.Convolution.Growth.weight
    have hn : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    exact mul_le_mul (mul_le_mul (le_add_of_nonneg_left zero_le_one) hh (by positivity)
      (by positivity)) (pow_le_pow_left₀ (by positivity) hn _) (by positivity) (by positivity)

theorem band_gevrey (hp : Bump e φ) (he : e ≤ 1/10) (hg : Gevrey univ φ) :
    Gevrey univ (b φ) := by
  have h := primitive_gevrey hp he hg
  exact Gevrey.sub isOpen_univ (Gevrey.sub isOpen_univ (Gevrey.const _ 1) h)
    (h.linear (-(ContinuousLinearMap.id ℝ ℝ)))

def core (φ : ℝ → ℝ) (x : Point) := cutoff x.1 * b φ x.2

theorem core_gevrey (hp : Bump e φ) (he : e ≤ 1/10) (hg : Gevrey univ φ) :
    Gevrey univ (core φ) :=
  Gevrey.mul isOpen_univ (cutoff_gevrey.linear (ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((band_gevrey hp he hg).linear (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem core_even (φ : ℝ → ℝ) : Function.Even (core φ) := by
  intro x
  rw [core,core,Prod.fst_neg,Prod.snd_neg,cutoff_even _,Band.b_even φ _]

theorem core_range (hp : Bump e φ) (he : e ≤ 1/10) (x : Point) : core φ x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (cutoff_range _).1 (band_range hp he _).1,
    (mul_le_of_le_one_right (cutoff_range _).1 (band_range hp he _).2).trans
      (cutoff_range _).2⟩

theorem core_weight (hp : Bump e φ) (he : e ≤ 1/10) (hg : Gevrey univ φ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ∀ x, ‖iteratedFDeriv ℝ k (core φ) x‖ ≤ weight A k := by
  obtain ⟨_,C,B,hC,hB,h⟩ := core_gevrey hp he hg
  have hC' : 1 ≤ 1+C := by linarith
  have hB' : 1 ≤ 1+B := by linarith
  refine ⟨(1+C)*(1+B),one_le_mul_of_one_le_of_one_le hC' hB',fun k x => ?_⟩
  by_cases hk : k = 0
  · subst k
    have hz := core_range hp he x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg hz.1,weight_zero]
    exact hz.2
  have hx := (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) : C ≤ 1+C).trans
    (le_self_pow₀ hC' hk)
  have hy : B^k ≤ (1+B)^k :=
    pow_le_pow_left₀ hB.le (le_add_of_nonneg_left zero_le_one) k
  have hf : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine (h k x (mem_univ _)).trans ?_
  rw [weight,mul_pow,PV.Convolution.Growth.weight]
  exact mul_le_mul (mul_le_mul hx hy (by positivity) (by positivity))
    (pow_le_pow_right₀ hf (by norm_num)) (by positivity) (by positivity)

end GsqgSingular.BareTangent
