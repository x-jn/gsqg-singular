/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileCapPassive
public import GsqgSingular.ActualEnergy

@[expose] public section

/-!
# Spatial persistence from capped energies

All Gronwall constants are independent of the cap. The exterior stream
may depend on time and no time derivative of it is required.
-/

noncomputable section
namespace GsqgSingular.FirstProfile.Cap

open Galerkin Set

variable {a b : ℝ → Coeff} {α S t C : ℝ} {B : Mode → ℝ}

def rhsTotal (α : ℝ) (b a : Coeff) (k : Mode) :=
  rhs α a a k + rhs 2 b a k

theorem derivative (hu : α ≤ 2)
    (ha : ∀ t ∈ Icc 0 S, Moment (a t) 1)
    (hb : ∀ t ∈ Icc 0 S, Moment (b t) 1)
    (hd : ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun s => a s k)
      (rhsTotal α (b t) (a t) k) (Icc 0 S) t)
    (hB : Summable B) (he : ∀ t ∈ Icc 0 S, ∀ k, ‖a t k‖ ≤ B k)
    (hC : ∀ t ∈ Icc 0 S, ∀ k, ‖rhsTotal α (b t) (a t) k‖ ≤ C)
    (n m : ℕ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => energy n m (a s))
      (rate n α m (a t) (a t) + rate n 2 m (b t) (a t)) (Icc 0 S) t := by
  let F := fun s k => weight n m k * ‖a s k‖^2
  let D := fun s k => 2*weight n m k * (star (a s k) * rhsTotal α (b s) (a s) k).re
  have h₀ : ∀ s ∈ Icc 0 S, Summable (F s) := fun s h => summable_energy n m (ha s h)
  have h₁ (k s) (h : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => F r k) (D s k) (Icc 0 S) s := by
    refine ((hd s h k).norm_sq.const_mul (weight n m k)).congr_deriv ?_
    rw [Complex.inner,mul_comm (rhsTotal _ _ _ _)]
    simp only [D,Complex.star_def]
    ring
  have h₂ (k s) (h : s ∈ Icc 0 S) : ‖D s k‖ ≤ 2*n * (B k * C) := by
    have hk := weight_nonneg n m k
    have hb := (norm_nonneg _).trans (he s h k)
    unfold D
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * weight n m k)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _) (by positivity)
    rw [norm_mul,norm_star]
    exact mul_le_mul (he s h k) (hC s h k) (norm_nonneg _) hb
  have hh := deriv_tsum_closed h₀ h₁ ((hB.mul_right C).mul_left ((2:ℝ)*n)) h₂ ht
  refine hh.congr_deriv ?_
  simp only [D,rhsTotal,mul_add,Complex.add_re]
  exact ((summable_rate n hu m (ha t ht) (ha t ht)).tsum_add
    (summable_rate n (le_refl (2:ℝ)) m (ha t ht) (hb t ht)))

/-- An order m estimate with only a second Wiener moment on the solution. -/
theorem bound (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    (ha₀ : Synthesis.Moments (a 0))
    (ha : ∀ t ∈ Icc 0 S, Moment (a t) 2)
    (hb : ∀ t ∈ Icc 0 S, Moment (b t) (2*m+2))
    (hs : ∀ t ∈ Icc 0 S, Synthesis.Symmetric (a t))
    (hd : ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun s => a s k)
      (rhsTotal α (b t) (a t) k) (Icc 0 S) t)
    (hB : Summable B) (he : ∀ t ∈ Icc 0 S, ∀ k, ‖a t k‖ ≤ B k)
    (hC : ∀ t ∈ Icc 0 S, ∀ k, ‖rhsTotal α (b t) (a t) k‖ ≤ C)
    {K : ℝ} (hk : 0 ≤ K)
    (hK : ∀ t ∈ Icc 0 S, moment (a t) 2 + 2*moment (b t) (2*m+2) ≤ K)
    (n : ℕ) (ht : t ∈ Icc 0 S) :
    energy n m (a t) ≤ hsEnergy m (a 0) * Real.exp (S * (4^m * K)) := by
  have hd' (r) (hr : r ∈ Icc 0 S) := derivative hu
    (fun s h => (ha s h).mono (by decide)) (fun s h => (hb s h).mono (by omega))
    hd hB he hC n m hr
  let E := fun s => energy n m (a s)
  have hc : ContinuousOn E (Icc 0 t) := fun r hr =>
    (hd' r (Icc_subset_Icc_right ht.2 hr)).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  have hk' (r) (hr : r ∈ Ioo 0 t) : ∃ d, HasDerivAt E d r ∧ d ≤ 4^m * K * E r := by
    have hv : r ∈ Ioo 0 S := ⟨hr.1,hr.2.trans_le ht.2⟩
    have h := Ioo_subset_Icc_self hv
    refine ⟨_,(hd' r h).hasDerivAt (Icc_mem_nhds hv.1 hv.2),?_⟩
    have he' := energy_nn n m (a r)
    have h₁ := (le_abs_self _).trans (active n hα hu m (ha r h) (hs r h))
    have h₂ := (le_abs_self _).trans (passive n (le_refl 2) m
      ((ha r h).mono (by decide)) (hb r h) (hs r h))
    have h₃ := ((add_le_add (control_le hα hu (ha r h)) le_rfl).trans (hK r h))
    unfold E
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (4:ℝ)^m)) he']
  have H := Lifetime.gronwall (g := fun _ => 4^m*K) ht.1 hc continuousOn_const hk'
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  have h₀ : E 0 ≤ hsEnergy m (a 0) := by
    have ht0 := left_mem_Icc.mpr (show 0 ≤ S from ht.1.trans ht.2)
    exact (summable_energy n m (ha 0 ht0)).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (Rate.summable_hs m ha₀)
  exact H.trans (mul_le_mul h₀ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2
    (by positivity))) (Real.exp_pos _).le ((energy_nn n m _).trans h₀))

theorem recover (m : ℕ) {a : Coeff} (ha : Moment a 2) {K : ℝ}
    (hb : ∀ n, energy n m a ≤ K) (k : Mode) :
    Decay.weight k ^ m * ‖a k‖ ≤ Real.sqrt (3 ^ m * K) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (hsWeight m k)
  have hh : weight n m k * ‖a k‖^2 ≤ energy n m a :=
    (summable_energy n m ha).le_tsum k (fun i _ =>
      mul_nonneg (weight_nonneg _ _ _) (sq_nonneg _))
  rw [weight,min_eq_left hn] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  calc
    _ ≤ (3 * (1 + freq k ^ 2)) ^ m * ‖a k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (Wiener.weight_sq_le k) m)
        (sq_nonneg _)
    _ ≤ 3 ^ m * K := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh.trans (hb n)) (by positivity)

theorem rapid (hα : 1 < α) (hu : α ≤ 2)
    (ha₀ : Synthesis.Moments (a 0))
    (ha : ∀ t ∈ Icc 0 S, Moment (a t) 2)
    (hb : ∀ t ∈ Icc 0 S, Synthesis.Moments (b t))
    (hs : ∀ t ∈ Icc 0 S, Synthesis.Symmetric (a t))
    (hd : ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun s => a s k)
      (rhsTotal α (b t) (a t) k) (Icc 0 S) t)
    (hB : Summable B) (he : ∀ t ∈ Icc 0 S, ∀ k, ‖a t k‖ ≤ B k)
    (hC : ∀ t ∈ Icc 0 S, ∀ k, ‖rhsTotal α (b t) (a t) k‖ ≤ C)
    (hA : ∃ A, ∀ t ∈ Icc 0 S, moment (a t) 2 ≤ A)
    (hE : ∀ j, ∃ A, ∀ t ∈ Icc 0 S, moment (b t) j ≤ A)
    (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 S, ∀ k : Mode,
      Decay.weight k ^ m * ‖a t k‖ ≤ K := by
  obtain ⟨A,hA⟩ := hA
  obtain ⟨E,hE⟩ := hE (2*m+2)
  let K := |A| + 2*|E|
  have hK (t) (ht : t ∈ Icc 0 S) :
      moment (a t) 2 + 2 * moment (b t) (2*m+2) ≤ K :=
    add_le_add ((hA t ht).trans (le_abs_self _))
      (mul_le_mul_of_nonneg_left ((hE t ht).trans (le_abs_self _)) (by norm_num))
  have H (t : ℝ) := bound (t := t) hα hu m ha₀ ha (fun t ht => hb t ht _) hs hd hB he hC
    (by unfold K; positivity : 0 ≤ K) hK
  refine ⟨Real.sqrt (3^m * (hsEnergy m (a 0) * Real.exp (S*(4^m*K)))),
    Real.sqrt_nonneg _,fun t ht => ?_⟩
  exact recover m (ha t ht) (fun n => H t n ht)

theorem moments_of_rapid {a : Coeff}
    (h : ∀ m : ℕ, ∃ K, ∀ k : Mode, Decay.weight k ^ m * ‖a k‖ ≤ K) :
    Synthesis.Moments a := by
  intro m
  obtain ⟨K,hK⟩ := h (m+4)
  exact Decay.summable_weighted_of_bound m hK

end GsqgSingular.FirstProfile.Cap
