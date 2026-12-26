/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetGap

@[expose] public section

/-!
# Uniform inverse diagonal jets

In the product of the divisor and its inverse, the term involving the
top derivative of the inverse has coefficient equal to the divisor.
All other terms use lower derivatives.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Bump Scales JetBound UniformJets)
open Horizontal Horizontal.VerticalJet

variable {α L R ε u v k ζ A B z : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ} {j : ℕ}

theorem inverse_derivative_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hj : 0 < j)
    (he : ∀ x, f x * g x = 1) (hA : 0 ≤ A)
    (ha : ∀ i ∈ Ioc 0 j, ‖iteratedDeriv i f z‖ ≤ A)
    (hb : ∀ i < j, ‖iteratedDeriv i g z‖ ≤ B) :
    ‖f z‖ * ‖iteratedDeriv j g z‖ ≤ binomialCost j * A * B := by
  have hf' : ContDiff ℝ j f := hf.of_le (by simp)
  have hg' : ContDiff ℝ j g := hg.of_le (by simp)
  have h : iteratedDeriv j (f*g) z = 0 := by
    rw [show f*g = fun _ => 1 from funext he,iteratedDeriv_const,ite_eq_right hj.ne']
  rw [iteratedDeriv_mul hf'.contDiffAt hg'.contDiffAt,Finset.sum_range_succ',
    Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Nat.sub_zero] at h
  rw [← norm_mul,eq_neg_of_add_eq_zero_right h,norm_neg,binomialCost,
    Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ ⟨Nat.succ_pos _,hi'⟩) (Nat.cast_nonneg _))
    (hb _ (by omega)) (norm_nonneg _) (by positivity)

def inverseDiagonal (φ : ℝ → ℝ) (α L u v z : ℝ) := (divisor φ α L u v z)⁻¹

def response (φ : ℝ → ℝ) (α L u v z : ℝ) :=
  Complex.I * (v:ℂ) * inverseDiagonal φ α L u v z

theorem multiplier_smooth (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hu : u ≠ 0) (v : ℝ) : ContDiff ℝ ∞ (inverseDiagonal φ α L u v) :=
  (divisor_smooth s p hL _ _).inv (divisor_ne _ _ _ hu _)

theorem multiplier_price (s : Scales (α-1) R ε) (p : Bump ε φ) (m : ℕ) :
    ∃ B > 0, ∀ L, RegularLength φ α R ε L → ∀ u v : ℝ, u ≠ 0 → |u|+|v|=1 →
      ∀ j ≤ m, ∀ z ∈ domain ε, ‖iteratedDeriv j (inverseDiagonal φ α L u v) z‖ ≤ B := by
  have hd := divisorGap_pos s
  induction m with
  | zero =>
    refine ⟨(divisorGap α R)⁻¹,inv_pos.mpr hd,fun L hL u v _ he j hj z hz => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero,inverseDiagonal,norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hd (divisor_lower hL he z hz)
  | succ m ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨A,hA,ha⟩ := divisor_price s p (m+1)
    refine ⟨max B (binomialCost (m+1)*A*B/divisorGap α R),hB.trans_le (le_max_left _ _),
      fun L hL u v hu he j hj z hz => ?_⟩
    rcases hj.eq_or_lt with rfl|hj'
    · apply le_trans _ (le_max_right _ _)
      rw [le_div_iff₀ hd,mul_comm]
      apply (mul_le_mul_of_nonneg_right (divisor_lower hL he z hz) (norm_nonneg _)).trans
      exact inverse_derivative_le (divisor_smooth s p hL.1 u v) (multiplier_smooth s p hL.1 hu v)
        (Nat.succ_pos _) (fun x => mul_inv_cancel₀ (divisor_ne _ _ _ hu _ x)) hA.le
        (fun i hi => ha L hL.1 u v he i hi z hz)
        (fun i hi => hb L hL u v hu he i (Nat.le_of_lt_succ hi) z hz)
    exact (hb L hL u v hu he j (Nat.le_of_lt_succ hj') z hz).trans (le_max_left _ _)

theorem multiplier_jets (s : Scales (α-1) R ε) (p : Bump ε φ) :
    ∃ A : ℕ → ℝ, (∀ j, 0 < A j) ∧ ∀ L, RegularLength φ α R ε L →
      ∀ u v : ℝ, u ≠ 0 → |u|+|v|=1 →
        UniformJets ε A (inverseDiagonal φ α L u v) ∧ UniformJets ε A (response φ α L u v) := by
  choose B hB hb using multiplier_price s p
  let A := fun j : ℕ => (j+1:ℝ)*B j
  have hA (j : ℕ) : 0 < A j := by have := hB j; unfold A; positivity
  refine ⟨A,hA,fun L hL u v hu he => ?_⟩
  have h : UniformJets ε A (inverseDiagonal φ α L u v) := by
    intro j
    have h₁ := Band.jet_bound_of_derivatives s
      ((multiplier_smooth s p hL.1 hu v).of_le (by simp) : ContDiff ℝ j (inverseDiagonal φ α L u v))
      (fun _ => B j) (hb j L hL u v hu he)
    rw [Band.Smooth.jetSum_const (hB j).le] at h₁
    exact h₁
  refine ⟨h,fun j => ((h j).smul (Complex.I * v)).weaken ?_⟩
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (hA j).le (by linarith [abs_nonneg u])

theorem unit_coordinates (hζ : ζ ≠ 0) (k : ℝ) :
    let w := (|ζ|+|k|)⁻¹
    0 < w ∧ w*ζ ≠ 0 ∧ |w*ζ| + |w*k| = 1 := by
  intro w
  have h := add_pos_of_pos_of_nonneg (abs_pos.mpr hζ) (abs_nonneg k)
  have hw : 0 < w := inv_pos.mpr h
  exact ⟨hw,mul_ne_zero hw.ne' hζ,by
    rw [abs_mul,abs_mul,abs_of_pos hw,← mul_add]
    exact inv_mul_cancel₀ h.ne'⟩

end GsqgSingular.Riesz
