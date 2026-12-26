/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Banach
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Capped analytic weights on the complete lattice

The cap applies only to the exponential. The horizontal polynomial still
uses the original frequency. In particular the derivative estimates
retain their exact total order. Infinity recovers the uncapped case.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet Weights

/-- Frequencies are indexed by all integers, including zero. -/
structure Grid where
  N : ℕ
  positive : 0 < N

namespace Grid

def freq (G : Grid) (j : ℤ) : ℝ := j / (G.N : ℝ)

@[simp] theorem freq_zero (G : Grid) : G.freq 0 = 0 := by simp [freq]

@[simp] theorem freq_neg (G : Grid) (j : ℤ) : G.freq (-j) = -G.freq j := by
  simp [freq, neg_div]

theorem freq_add (G : Grid) (i j : ℤ) : G.freq (i+j) = G.freq i + G.freq j := by
  simp [freq, add_div]

theorem freq_sum (G : Grid) {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    G.freq (∑ i, k i) = ∑ i, G.freq (k i) := by
  simp [freq, Finset.sum_div]

theorem freq_injective (G : Grid) : Function.Injective G.freq := by
  intro i j h
  exact Int.cast_injective (div_left_inj₀ (Nat.cast_ne_zero.mpr G.positive.ne' :
    (G.N : ℝ) ≠ 0) |>.mp h)

/-- Integer harmonics occur on every lattice. -/
@[simp] theorem harmonic (G : Grid) (j : ℤ) : G.freq (j * G.N) = j := by
  have hn := (Nat.cast_ne_zero.mpr G.positive.ne' : (G.N : ℝ) ≠ 0)
  simp [freq, hn]

end Grid

def height (K : ℝ≥0∞) (k : ℝ) := if K = ∞ then |k| else min |k| K.toReal

@[simp] theorem height_top (k : ℝ) : height ∞ k = |k| := by simp [height]

@[simp] theorem height_finite {R : ℝ} (hR : 0 ≤ R) (k : ℝ) :
    height (ENNReal.ofReal R) k = min |k| R := by
  simp [height, ENNReal.toReal_ofReal hR]

@[simp] theorem height_zero (K : ℝ≥0∞) : height K 0 = 0 := by
  simp [height]

@[simp] theorem height_neg (K : ℝ≥0∞) (k : ℝ) : height K (-k) = height K k := by
  simp [height]

theorem height_nonneg (K : ℝ≥0∞) (k : ℝ) : 0 ≤ height K k := by
  unfold height
  split <;> positivity

theorem height_le (K : ℝ≥0∞) (k : ℝ) : height K k ≤ |k| := by
  unfold height
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem height_mono {K R : ℝ≥0∞} (h : K ≤ R) (k : ℝ) : height K k ≤ height R k := by
  by_cases hr : R = ∞
  · rw [hr, height_top]
    exact height_le _ _
  have hk : K ≠ ∞ := ne_top_of_le_ne_top hr h
  rw [height, ite_eq_right hk, height, ite_eq_right hr]
  exact min_le_min le_rfl (ENNReal.toReal_mono hr h)

theorem height_add (K : ℝ≥0∞) (k l : ℝ) :
    height K (k+l) ≤ height K k + height K l := by
  by_cases hk : K = ∞
  · simpa [hk] using abs_add_le k l
  have hp : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  simp only [height, ite_eq_right hk]
  by_cases h : |k| ≤ K.toReal
  · rw [min_eq_left h]
    by_cases h' : |l| ≤ K.toReal
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans (abs_add_le _ _)
    · rw [min_eq_right (le_of_not_ge h')]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min (abs_nonneg _) hp))

theorem height_sum (K : ℝ≥0∞) {ι : Type*} (s : Finset ι) (k : ι → ℝ) :
    height K (∑ i ∈ s, k i) ≤ ∑ i ∈ s, height K (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (height_add _ _ _).trans (add_le_add le_rfl ih)

variable {T : Type*} [TopologicalSpace T] {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {W : Weights T} {K : ℝ≥0∞}

/-- At each frequency only the radius is renormalized. The time
allowance, the polynomial scale and the vertical jet are unchanged. -/
def atFreq (W : Weights T) (K : ℝ≥0∞) (k : ℝ) : Weights T where
  ω := W.ω
  ρ := ⟨fun t => W.ρ t * (height K k / |k|), W.ρ.continuous.mul continuous_const⟩
  w := W.w
  ω_pos := W.ω_pos
  ρ_nonneg := fun t => mul_nonneg (W.ρ_nonneg t) (div_nonneg (height_nonneg _ _) (abs_nonneg _))
  w_pos := W.w_pos

theorem factor_eq (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (t : T) :
    (atFreq W K k).factor k t = Real.exp (W.ρ t * height K k) / W.w t := by
  change Real.exp (W.ρ t * (height K k / |k|) * |k|) / W.w t = _
  by_cases hk : k = 0
  · simp [hk]
  rw [mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr hk)]

variable {ι : Type*} [Fintype ι] {U : ι → Weights T}

theorem factor_sum (K : ℝ≥0∞) (k : ι → ℝ) (t : T)
    (hρ : ∀ i, W.ρ t ≤ (U i).ρ t) (hw : (∏ i, (U i).w t) ≤ W.w t) :
    (atFreq W K (∑ i, k i)).factor (∑ i, k i) t ≤
      ∏ i, (atFreq (U i) K (k i)).factor (k i) t := by
  simp only [factor_eq, Finset.prod_div_distrib, ← Real.exp_sum]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (Finset.prod_pos fun i _ => (U i).w_pos t) hw
  apply Real.exp_monotone
  refine (mul_le_mul_of_nonneg_left (height_sum K _ k) (W.ρ_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hρ i) (height_nonneg _ _)

variable [CompactSpace T]

def weight (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (u : C(T, Jet E m)) :=
  (atFreq W K k).envelope k u

theorem weight_eq (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (u : C(T, Jet E m)) :
    weight W K k u = ⨆ t, Real.exp (W.ρ t * height K k) / W.w t * A (W.ω t) k (u t) := by
  rw [weight, envelope_eq]
  exact iSup_congr fun t => congrArg (· * A (W.ω t) k (u t)) (factor_eq W K k t)

theorem weight_nonneg (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (u : C(T, Jet E m)) :
    0 ≤ weight W K k u := norm_nonneg _

theorem weight_tuple (K : ℝ≥0∞) (k : ι → ℝ) (u : ι → C(T, Jet E m)) (v : C(T, Jet E m))
    (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t) (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, A (W.ω t) (∑ i, k i) (v t) ≤ C * ∏ i, A ((U i).ω t) (k i) (u i t)) :
    weight W K (∑ i, k i) v ≤ C * ∏ i, weight (U i) K (k i) (u i) := by
  refine envelope_le _ _ _ (mul_nonneg hC
    (Finset.prod_nonneg fun i _ => weight_nonneg _ _ _ _)) fun t => ?_
  refine (mul_le_mul (factor_sum K k t (hρ t) (hw t)) (hb t)
    (A_nonneg (W.ω_pos t).le _ _) (Finset.prod_nonneg fun i _ =>
      (atFreq (U i) K (k i)).factor_pos _ _ |>.le)).trans ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => mul_nonneg
      ((atFreq (U i) K (k i)).factor_pos _ _).le (A_nonneg ((U i).ω_pos t).le _ _))
      (fun i _ => (atFreq (U i) K (k i)).le_envelope _ _ _)) hC

end GsqgSingular.Horizontal.Capped
