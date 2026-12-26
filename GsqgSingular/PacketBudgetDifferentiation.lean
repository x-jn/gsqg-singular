/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Differentiating a graded Banach-valued series on a closed interval

This applies the slope argument from ActualEnergy to a general Banach
space and an arbitrary index set. The same marked series controls both
the full value and the radial derivative, including both endpoints.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Set Filter
open scoped Topology

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R r : ℝ} {X : I → E} {d : I → ℕ}

theorem closed_series {S : Set ℝ} (hS : Convex ℝ S) {F D : ℝ → I → E} {M : I → ℝ}
    (hF : ∀ t ∈ S, Summable (F t))
    (hD : ∀ i t, t ∈ S → HasDerivWithinAt (fun s => F s i) (D t i) S t)
    (hM : Summable M) (hb : ∀ i t, t ∈ S → ‖D t i‖ ≤ M i) (hr : r ∈ S) :
    HasDerivWithinAt (fun t => ∑' i, F t i) (∑' i, D r i) S r := by
  let L := 𝓝[S \ {r}] r
  have he : ∀ᶠ t in L, t ∈ S ∧ t ≠ r := eventually_mem_nhdsWithin
  have hs : Tendsto (fun t => ∑' i, slope (fun s => F s i) r t) L (𝓝 (∑' i, D r i)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun t i => slope (fun s => F s i) r t) hM
      (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (hD i r hr)) ?_
    filter_upwards [he] with t ht
    intro i
    have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (hD i) (hb i) hr ht.1
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr ht.2)),mul_comm]
    exact h
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hs.congr'
  filter_upwards [he] with t ht
  simp only [slope_def_module]
  rw [((hF t ht.1).sub (hF r hr)).tsum_const_smul,(hF t ht.1).tsum_sub (hF r hr)]

def markedSize (d : I → ℕ) (X : I → E) (R : ℝ) (i : I) :=
  (1+(d i:ℝ)) * R^d i * ‖X i‖

def amplitudeTerm (d : I → ℕ) (X : I → E) (r : ℝ) (i : I) :=
  r^d i • X i

def derivativeTerm (d : I → ℕ) (X : I → E) (r : ℝ) (i : I) :=
  ((d i:ℝ) * r^(d i-1)) • X i

omit [CompleteSpace E] in
theorem marked_norm (hd : ∀ i, 1 ≤ d i) (X : I → E) (r : ℝ) (i : I) :
    ‖amplitudeTerm d X r i‖ + |r| * ‖derivativeTerm d X r i‖ = markedSize d X |r| i := by
  have he : |r| ^ d i = |r| ^ (d i - 1) * |r| := by
    rw [← pow_succ,Nat.sub_add_cancel (hd i)]
  simp only [amplitudeTerm,derivativeTerm,markedSize,norm_smul,
    Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (d i) : (0 : ℝ) ≤ d i)]
  rw [he]
  ring

omit [CompleteSpace E] in
theorem amplitude_limit (hd : ∀ i, 1 ≤ d i) (X : I → E)
    (hr : |r| ≤ R) (i : I) :
    ‖amplitudeTerm d X r i‖ ≤ markedSize d X R i := by
  refine (le_add_of_nonneg_right
    (mul_nonneg (abs_nonneg r) (norm_nonneg (derivativeTerm d X r i)))).trans ?_
  rw [marked_norm hd]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr _) (by positivity))
    (norm_nonneg _)

omit [CompleteSpace E] in
theorem derivative_limit (hd : ∀ i, 1 ≤ d i) (X : I → E)
    (hR : 0 < R) (hr : |r| ≤ R) (i : I) :
    ‖derivativeTerm d X r i‖ ≤ markedSize d X R i / R := by
  have hm : ‖derivativeTerm d X r i‖ ≤ ‖derivativeTerm d X R i‖ := by
    simp only [derivativeTerm,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_pos hR]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr _) (abs_nonneg _))
      (norm_nonneg _)
  have hh := marked_norm hd X R i
  rw [abs_of_pos hR] at hh
  refine hm.trans ((le_div_iff₀ hR).mpr ?_)
  rw [mul_comm,← hh]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem graded_derivative (hd : ∀ i, 1 ≤ d i)
    (hR : 0 < R) (hs : Summable (markedSize d X R)) (hr : |r| ≤ R) :
    Summable (amplitudeTerm d X r) ∧ Summable (derivativeTerm d X r) ∧
    HasDerivWithinAt (fun s => ∑' i, amplitudeTerm d X s i) (∑' i, derivativeTerm d X r i)
      (Icc (-R) R) r := by
  have ht {s} (h : |s| ≤ R) := Summable.of_norm_bounded hs (amplitude_limit hd X h)
  have hds := hs.div_const R
  refine ⟨ht hr,Summable.of_norm_bounded hds (derivative_limit hd X hR hr),
    closed_series (convex_Icc (-R) R) (fun _ h => ht (abs_le.mpr h)) ?_
      hds (fun i _ h => derivative_limit hd X hR (abs_le.mpr h) i) (abs_le.mp hr)⟩
  intro i t _
  exact ((hasDerivAt_pow (d i) t).smul_const (X i)).hasDerivWithinAt

theorem graded_sum (hd : ∀ i, 1 ≤ d i)
    (hR : 0 < R) (hs : Summable (markedSize d X R)) (hr : |r| ≤ R) :
    Summable (amplitudeTerm d X r) ∧ Summable (derivativeTerm d X r) ∧
    ‖∑' i, amplitudeTerm d X r i‖ + |r| * ‖∑' i, derivativeTerm d X r i‖ ≤
      ∑' i, markedSize d X |r| i := by
  have hs₀ := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (amplitude_limit hd X hr) hs
  have hs₁ := Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (derivative_limit hd X hR hr) (hs.div_const _)
  refine ⟨hs₀.of_norm,hs₁.of_norm,?_⟩
  refine (add_le_add (norm_tsum_le_tsum_norm hs₀)
    (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs₁) (abs_nonneg _))).trans_eq ?_
  rw [← tsum_mul_left, ← hs₀.tsum_add (hs₁.mul_left _)]
  exact tsum_congr (marked_norm hd X r)

end GsqgSingular.PacketBudget
