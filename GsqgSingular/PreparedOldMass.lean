/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldCoefficient
public import GsqgSingular.PacketBudgetHarmonic

@[expose] public section

/-!
# A common time envelope for the complex-disc bound

Take the supremum before summation. The positive-index estimate
counts both signs. A separate zero term in the signed sum keeps the
constants unchanged. There is no continuity assumption at this step.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff ComplexConjugate Topology
namespace GsqgSingular.PreparedOld

variable {T : Type*} [Nonempty T] {lam : T → ℝ} {A Ξ lo C B d R : ℝ}
  {N : ℕ} {G : T → Jets}

def commonWeight (A Ξ : ℝ) (lam : T → ℝ) (n : ℤ) : ℝ :=
  ⨆ t, bandHeight Ξ (lam t / A) n

omit [Nonempty T] in
theorem weight_le (n : ℤ) (hl : ∀ t, 0 ≤ lam t / A) :
    0 ≤ commonWeight A Ξ lam n :=
  Real.iSup_nonneg fun t => bandHeight_nonneg _ (hl t) _

omit [Nonempty T] in
theorem weight_even (A Ξ : ℝ) (lam : T → ℝ) (n : ℤ) :
    commonWeight A Ξ lam (-n) = commonWeight A Ξ lam n := by
  simp [commonWeight,bandHeight]

omit [Nonempty T] in
theorem bandHeight_le (t : T) (n : ℤ) (hstep : ∀ t, lam t / A ≤ Ξ) (hΞ : 0 ≤ Ξ) :
    bandHeight Ξ (lam t / A) n ≤ commonWeight A Ξ lam n := by
  apply le_ciSup (f := fun u => bandHeight Ξ (lam u / A) n)
  refine ⟨Ξ,?_⟩
  rintro _ ⟨u,rfl⟩
  simp only [bandHeight]
  split
  · exact hstep u
  · exact hΞ

omit [Nonempty T] in
theorem weight_sum {U : ℝ} (hA : 0 < A) (hl : ∀ t, 0 < lam t)
    (hs : Summable (fun n : ℕ => ⨆ t, PacketBudget.sample A Ξ (lam t) n))
    (hu : (∑' n : ℕ, ⨆ t, PacketBudget.sample A Ξ (lam t) n) ≤ U) :
    Summable (commonWeight A Ξ lam) ∧ (∑' n, commonWeight A Ξ lam n) ≤ U := by
  let W := commonWeight A Ξ lam
  let F (n : ℕ) := ⨆ t, PacketBudget.sample A Ξ (lam t) n
  have h₁ (n : ℕ) : F n = (if n = 0 then 1 else 2) * W n := by
    have he (t : T) : PacketBudget.sample A Ξ (lam t) n =
        (if n = 0 then 1 else 2) * bandHeight Ξ (lam t / A) n := by
      rw [PacketBudget.sample,bandHeight,Int.cast_natCast,
        abs_of_nonneg (mul_nonneg (div_pos (hl t) hA).le (Nat.cast_nonneg _)),
        div_mul_eq_mul_div,mul_div_assoc]
      split <;> simp
    unfold F W commonWeight
    simp_rw [he]
    rw [Real.mul_iSup_of_nonneg (by split <;> norm_num)]
  have hn (n : ℤ) : 0 ≤ W n := weight_le n fun t => (div_pos (hl t) hA).le
  have hp : Summable fun n : ℕ => W n := by
    refine Summable.of_nonneg_of_le (fun n => hn n) ?_ hs
    intro n
    change W n ≤ F n
    rw [h₁]
    exact le_mul_of_one_le_left (hn n) (by split <;> norm_num)
  have hn' : Summable (fun n : ℕ => W (-n)) := hp.congr fun n => (weight_even A Ξ lam n).symm
  refine ⟨Summable.of_nat_of_neg hp hn',le_trans (le_of_eq ?_) hu⟩
  change (∑' n, W n) = ∑' n, F n
  rw [Summable.tsum_of_nat_of_neg hp hn',← hp.tsum_add hn']
  have he (n : ℕ) : W n + W (-n) = F n + (if n = 0 then W 0 else 0) := by
    rw [show W (-n) = W n from weight_even A Ξ lam n,h₁]
    by_cases h : n = 0 <;> simp [h,two_mul]
  simp_rw [he]
  rw [(hs.hasSum.add (hasSum_ite_eq (0:ℕ) (W 0))).tsum_eq,add_sub_cancel_right]

theorem commonWeight_sum (hA : 0 < A) (hΞ : 0 < Ξ) (hlo : 0 < lo)
    (hmin : ∀ t, lo ≤ lam t) (hstep : ∀ t, lam t / A ≤ Ξ) :
    Summable (commonWeight A Ξ lam) ∧
    (∑' n, commonWeight A Ξ lam n) ≤ Ξ + 4*Ξ*(1+log (⌈2*Ξ*A/lo⌉₊ : ℝ)) := by
  obtain ⟨_,hs,hu⟩ := PacketBudget.sample_sum hA hΞ hlo hmin hstep
  exact weight_sum hA (fun t => hlo.trans_le (hmin t)) hs hu

abbrev Disc := {z : ℂ // ‖z‖ ≤ 2}

instance : Nonempty Disc := ⟨⟨0,by simp⟩⟩

def gradientValue (N : ℕ) (Ξ h : ℝ) (G : Jets) (n : ℤ) (z : ℂ) :=
  |h*n| * ‖sharpHat N Ξ h G n z‖ + ‖deriv (sharpHat N Ξ h G n) z‖

def gradientPeak (N : ℕ) (A Ξ : ℝ) (lam : T → ℝ) (G : T → Jets) (n : ℤ) :=
  ⨆ p : T × Disc, gradientValue N Ξ (lam p.1/A) (G p.1) n p.2

theorem peak_finite (hG : ∀ t, Data C B d R N (G t)) (hsc : Scales C d Ξ N)
    (hl : ∀ t, 0 ≤ lam t / A) (hstep : ∀ t, lam t / A ≤ Ξ) (n : ℤ) :
    BddAbove (range fun p : T × Disc => gradientValue N Ξ (lam p.1/A) (G p.1) n p.2) ∧
    gradientPeak N A Ξ lam G n ≤
      2 * gradientUnit C B d R N * commonWeight A Ξ lam n := by
  have hb (p : T × Disc) : gradientValue N Ξ (lam p.1/A) (G p.1) n p.2 ≤
        2 * gradientUnit C B d R N * commonWeight A Ξ lam n :=
    ((hG p.1).gradient_hat hsc (hl p.1) n p.2.property).trans
      (mul_le_mul_of_nonneg_left (bandHeight_le p.1 n hstep hsc.pos.le)
        (mul_nonneg zero_le_two (hG p.1).unit_nonneg))
  exact ⟨⟨_,by rintro _ ⟨p,rfl⟩; exact hb p⟩,ciSup_le hb⟩

theorem peak_dominates (hG : ∀ t, Data C B d R N (G t)) (hsc : Scales C d Ξ N)
    (hl : ∀ t, 0 ≤ lam t / A) (hstep : ∀ t, lam t / A ≤ Ξ) (n : ℤ)
    (t : T) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    gradientValue N Ξ (lam t/A) (G t) n z ≤ gradientPeak N A Ξ lam G n :=
  le_ciSup (peak_finite hG hsc hl hstep n).1 (t,⟨z,hz⟩)

theorem peak_sum {U : ℝ} (hG : ∀ t, Data C B d R N (G t)) (hsc : Scales C d Ξ N)
    (hl : ∀ t, 0 ≤ lam t / A) (hstep : ∀ t, lam t / A ≤ Ξ)
    (hw : Summable (commonWeight A Ξ lam)) (hu : ∑' n, commonWeight A Ξ lam n ≤ U) :
    Summable (gradientPeak N A Ξ lam G) ∧
      (∑' n, gradientPeak N A Ξ lam G n) ≤ 2 * gradientUnit C B d R N * U := by
  have he (n : ℤ) : 0 ≤ gradientPeak N A Ξ lam G n := by
    apply Real.iSup_nonneg
    intro p
    unfold gradientValue
    positivity
  have hm := hw.mul_left (2 * gradientUnit C B d R N)
  have hb (n : ℤ) := (peak_finite hG hsc hl hstep n).2
  have hs := Summable.of_nonneg_of_le he hb hm
  refine ⟨hs,(hs.tsum_le_tsum hb hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg zero_le_two
    (hG (Classical.arbitrary T)).unit_nonneg)

end GsqgSingular.PreparedOld
