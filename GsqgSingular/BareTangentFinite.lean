/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentInteraction
public import GsqgSingular.BareTangentCatalan

@[expose] public section

/-!
# Finite sums of the nonlinear coefficients
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent

open PV (radius)
open PV.Convolution (mask green masked_integrable)

variable {S : Set Point} {V : Point → Set Point} {A α δ r M P : ℝ}
variable {O : Point →L[ℝ] Point} {m k n : ℕ} {f : Field}

theorem Bound.smul (h : Bound S V A m f M) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    Bound S V A m (a • f) (|a| * M) := by
  intro k hk z hz v hv
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt, smul_apply,
    smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ hk z hz v hv) (abs_nonneg _)

section Sum
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {F : ι → Field} {G : κ → Field}

theorem smooth_sum (hF : ∀ i ∈ I, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (∑ i ∈ I, F i) := by
  rw [show (∑ i ∈ I, F i) = fun x => ∑ i ∈ I, F i x from
    funext (fun x => Finset.sum_apply x I F)]
  exact ContDiff.sum hF

theorem regular_sum (hF : ∀ i ∈ I, SmoothPeriodic (F i)) :
    SmoothPeriodic (∑ i ∈ I, F i) := by
  refine ⟨smooth_sum (fun i hi => (hF i hi).1), ?_⟩
  intro x q
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i hi => (hF i hi).2 _ _)

theorem bound_sum {B : ι → ℝ} (hF : ∀ i ∈ I, ContDiff ℝ ∞ (F i))
    (hB : ∀ i ∈ I, Bound S V A m (F i) (B i)) :
    Bound S V A m (∑ i ∈ I, F i) (∑ i ∈ I, B i) := by
  intro k hk z hz v hv
  have hc : ∀ i ∈ I, ContDiffAt ℝ k (F i) z :=
    fun i hi => ((hF i hi).of_le (by simp)).contDiffAt
  rw [iteratedFDeriv_sum_apply hc, sum_apply, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (fun i hi => hB i hi k hk z hz v hv))

theorem support_sum (hc : IsClosed S) (hF : ∀ i ∈ I, tsupport (F i) ⊆ S) :
    tsupport (∑ i ∈ I, F i) ⊆ S := by
  apply closure_minimal _ hc
  intro x hx
  by_contra hn
  apply hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => by
    by_contra h
    exact hn (hF i hi (subset_closure h)))

theorem derivative_sum (hF : ∀ i ∈ I, ContDiff ℝ ∞ (F i)) (x v : Point) :
    fderiv ℝ (∑ i ∈ I, F i) x v = ∑ i ∈ I, fderiv ℝ (F i) x v := by
  have hd : ∀ i ∈ I, DifferentiableAt ℝ (F i) x :=
    fun i hi => (hF i hi).differentiable (by simp) x
  rw [fderiv_sum hd, sum_apply]

theorem potential_sum (δ : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hF : ∀ i ∈ I, SmoothPeriodic (F i)) :
    potential α δ r O (∑ i ∈ I, F i) = ∑ i ∈ I, potential α δ r O (F i) := by
  funext x
  have hi : ∀ i ∈ I, Integrable (fun y => (mask r O * green α) y * F i (x-y)) := by
    intro i h
    exact masked_integrable hb hr hO ((hF i h).1.continuous.comp
      (continuous_const.sub continuous_id))
  simp only [potential, Pi.smul_apply, smul_eq_mul, convolution, Finset.sum_apply,
    Finset.mul_sum]
  rw [integral_finsetSum I hi, Finset.mul_sum]

theorem bracket_sum (δ : ℝ) (hF : ∀ i ∈ I, ContDiff ℝ ∞ (F i))
    (hG : ∀ j ∈ J, ContDiff ℝ ∞ (G j)) :
    bracket δ (∑ i ∈ I, F i) (∑ j ∈ J, G j) =
      ∑ p ∈ I ×ˢ J, bracket δ (F p.1) (G p.2) := by
  funext x
  simp only [bracket, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, d,
    smul_eq_mul, derivative_sum hF, derivative_sum hG, Finset.sum_apply,
    Finset.sum_product, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  congr 1 <;> apply Finset.sum_comm

theorem interaction_sum (δ : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hF : ∀ i ∈ I, SmoothPeriodic (F i))
    (hG : ∀ j ∈ J, ContDiff ℝ ∞ (G j)) :
    interaction α δ r O (∑ i ∈ I, F i) (∑ j ∈ J, G j) =
      ∑ p ∈ I ×ˢ J, interaction α δ r O (F p.1) (G p.2) := by
  rw [interaction, potential_sum δ hb hr hO hF]
  exact bracket_sum δ (fun i hi => (potential_regular δ hb hr hO (hF i hi)).1) hG

end Sum

theorem profile_bound {F : ℕ → Field} (hA : 0 ≤ A) (hP : 0 ≤ P) (hp : 8*P ≤ 1/2)
    (hf : ∀ i ≤ n, SmoothPeriodic (F i))
    (hF : ∀ i ≤ n, Bound S V A (m+n-i) (F i) (coefficient P i)) :
    Bound S V A m (∑ i ∈ Finset.range (n+1), F i) 4 := by
  refine (bound_sum (B := coefficient P)
    (fun i hi => (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1) ?_).weaken
      hA (coefficient_sum hP hp n)
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact (hF i h).lower (by omega)

end GsqgSingular.BareTangent
