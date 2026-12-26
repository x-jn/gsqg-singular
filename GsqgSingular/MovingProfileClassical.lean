/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileDifferential
public import GsqgSingular.MovingProfileInput

@[expose] public section

/-!
# Full early decay and pointwise differentiation on the late clock

The threshold for the early estimate is common to all powers. The
late derivative is computed throughout the closed interval, using
the inverse clock and a single matrix-valued integral.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open OldField MovingFrame StripTimes PacketBudget TimeChange

variable {α R e D E A a T S d : ℝ} {φ v : ℝ → ℝ} {W U F : ℝ → Field}

theorem q_order {l m : ℝ} (hl : 1 ≤ l) (h : l ≤ m) : q l ≤ q m := by
  have hL : 1 ≤ nextScale l := Real.one_le_rpow hl (by norm_num)
  have hM : nextScale l ≤ nextScale m :=
    Real.rpow_le_rpow (zero_le_one.trans hl) h (by norm_num)
  exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (Real.log_nonneg hL)
    (Real.log_le_log (zero_lt_one.trans_le hL) hM) 2)

theorem matrix_rapid (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ) (hE : 0 ≤ E) :
    ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ l ≥ l₀, ∀ {W : Field},
      Uniform 1 W → Core W →
      (∀ z : Point, |z.1| ≤ radius α 20 l → |W z - strip φ z| ≤ E*epsilon l^2) →
      ‖center α (radius α 20 l) W - EarlyStretch.base (baseSpeed α φ)‖ ≤ C * q l ^ (-(n:ℝ)) := by
  obtain ⟨G,hG,h⟩ := matrix_scalar ha hu s hp hE
  obtain ⟨l₀,h₀⟩ := eventually_atTop.1 (((eventually_ge_atTop (1:ℝ)).and
    (cutoff_lower ha hu)).and (matrix_small ha hu hG 0))
  refine ⟨l₀,(h₀ _ le_rfl).1.1,?_⟩
  intro n
  obtain ⟨m,hm⟩ := eventually_atTop.1 (matrix_small ha hu hG n)
  have hq := q_pos m
  refine ⟨q m ^ n,by positivity,?_⟩
  intro l hl W hw hc he
  obtain ⟨⟨hl',hd⟩,hs⟩ := h₀ l hl
  have h₁ := h hd (r := 0) le_rfl hw hc (by simpa only [zero_add] using he)
  rw [zero_add] at h₁
  have ht := q_pos l
  refine h₁.trans ?_
  rcases le_total m l with hml|hml
  · exact (hm _ hml).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (q_ge_one m)))
  rw [neg_zero,Real.rpow_zero] at hs
  rw [Real.rpow_neg ht.le,Real.rpow_natCast,← div_eq_mul_inv]
  exact hs.trans ((one_le_div (by positivity)).mpr
    (pow_le_pow_left₀ ht.le (q_order hl' hml) n))

/-- Actual time derivative in the clock variable. -/
def clockRate (a T : ℝ) (v : ℝ → ℝ) (F : ℝ → Field) (s : ℝ) : Field :=
  fun z => F (physical a T v s) z / v (physical a T v s)

theorem matrix_clock_derivative (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a T S d A E : ℝ} {v : ℝ → ℝ} {W U F : ℝ → Field},
      small ≤ d → 0 ≤ E → Change a T v → clock T v a ≤ -S →
      EqOn W U (Icc a T) →
      (∀ t ∈ Icc a T, Uniform A (W t)) → (∀ t ∈ Icc a T, Core (W t)) →
      (∀ t ∈ Icc a T, clock T v t ∈ Icc (-S) 0 → ∀ z, ‖z‖ ≤ d →
        HasDerivWithinAt (fun x => U x z) (F t z) (Icc a T) t ∧
        |F t z| ≤ E*(1+|z.1|)*v t) →
      ∀ s ∈ Icc (-S) 0,
        HasDerivWithinAt (fun x => center α d (W (physical a T v x)))
          (response α d (clockRate a T v F s)) (Icc (-S) 0) s ∧
        ‖response α d (clockRate a T v F s)‖ ≤ C*E := by
  obtain ⟨C,hC,h⟩ := center_derivative ha hu
  refine ⟨C,hC,?_⟩
  intro a T S d A E v W U F hd hE H hs heq hw hc hD
  have hJ : Icc (-S) 0 ⊆ span a T v := Icc_subset_Icc_left hs
  refine h (U := W ∘ physical a T v) (F := clockRate a T v F) hd hE
    (fun s hx => hw _ (H.back (hJ hx))) (fun s hx => hc _ (H.back (hJ hx))) ?_
  intro s hx z hz
  have hm := hJ hx
  have ht := H.back hm
  have hv := H.pos _ ht
  obtain ⟨hd',hb⟩ := hD _ ht (by rwa [H.right hm]) z hz
  have hw' : HasDerivWithinAt (fun t => W t z) (F (physical a T v s) z) (Icc a T)
      (physical a T v s) :=
    hd'.congr (fun _ hq => congrFun (heq hq) z) (congrFun (heq ht) z)
  refine ⟨(H.pull hm hw').mono hJ,?_⟩
  rw [clockRate,abs_div,abs_of_pos hv]
  exact (div_le_iff₀ hv).mpr hb

end GsqgSingular.MovingProfile
end
