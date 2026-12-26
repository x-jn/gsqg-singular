/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSlot

@[expose] public section

/-!
# Comparison of the inserted contributions on each frequency fiber

The carrier frequencies enter only through the support of the
nondistinguished slots. Tuples with a vanishing factor have zero
cost and impose no separation condition.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Capped (convolutionMajor convolutionMajor_sum Tuples fiberSum fiberSum_hasSum)

variable {n : ℕ} (i : Fin (n+2)) {x a y t : ℤ → ℝ} {B B' D A Y : ℝ}

theorem tagged_cost (B : ℝ) (x y : ℤ → ℝ) (k : Fin (n+2) → ℤ) :
    convolutionMajor B (tagged i x y) k =
      B * (x (k i) * ∏ l ∈ Finset.univ.erase i, y (k l)) := by
  rw [convolutionMajor,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine congrArg (B * ·) (congrArg₂ (· * ·) (by simp [tagged]) (Finset.prod_congr rfl ?_))
  intro l hl
  exact ite_eq_right (Finset.mem_erase.mp hl).1

theorem tagged_sum (B : ℝ) (ha : HasSum a A) (hy : HasSum y Y) :
    HasSum (fiberSum (convolutionMajor B (tagged i a y))) (B * (A * Y^(n+1))) := by
  have h := convolutionMajor_sum B (tagged_summable i ha.summable hy.summable)
  apply fiberSum_hasSum
  convert h using 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hl (l : Fin (n+2)) (hl : l ∈ Finset.univ.erase i) :
      (∑' j, tagged i a y l j) = Y := by
    simpa only [tagged,ite_eq_right (Finset.mem_erase.mp hl).1] using hy.tsum_eq
  rw [Finset.prod_congr rfl hl,Finset.prod_const,Finset.card_erase_of_mem
    (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  simp only [tagged,↓reduceIte,ha.tsum_eq,show n + 2 - 1 = n+1 by omega]

theorem tagged_transfer (hB : 0 ≤ B) (hB' : B ≤ B') (hD : 0 ≤ D)
    (hx : Summable x) (ha : Summable a) (hy : Summable y)
    (ha₀ : ∀ j, 0 ≤ a j) (hy₀ : ∀ j, 0 ≤ y j)
    (he : ∀ k : Fin (n+2) → ℤ, (∀ l, l ≠ i → y (k l) ≠ 0) →
      t (∑ l, k l) * x (k i) ≤ D * a (k i)) (j : ℤ) :
    t j * fiberSum (convolutionMajor B (tagged i x y)) j ≤
      D * fiberSum (convolutionMajor B' (tagged i a y)) j := by
  have hu := (convolutionMajor_sum B (tagged_summable i hx hy)).summable.subtype
    (fun k => j = ∑ l, k l)
  have hv := (convolutionMajor_sum B' (tagged_summable i ha hy)).summable.subtype
    (fun k => j = ∑ l, k l)
  refine hasSum_le ?_ (hu.hasSum.mul_left (t j)) (hv.hasSum.mul_left D)
  intro k
  change t j * convolutionMajor B (tagged i x y) k.val ≤ D * convolutionMajor B' (tagged i a y) k.val
  rw [tagged_cost,tagged_cost,mul_left_comm (t j) B,mul_left_comm D B',
    ← mul_assoc (t j),← mul_assoc D]
  let e := ∏ l ∈ Finset.univ.erase i, y (k.val l)
  have h₀ : 0 ≤ e := Finset.prod_nonneg fun _ _ => hy₀ _
  by_cases h : e = 0
  · simp only [show (∏ l ∈ Finset.univ.erase i, y (k.val l)) = 0 from h,mul_zero,le_refl]
  have hm : ∀ l, l ≠ i → y (k.val l) ≠ 0 := fun l hl hz =>
    h (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩) hz)
  have hj := he k.val hm
  rw [← k.property] at hj
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj h₀) hB).trans
    (mul_le_mul_of_nonneg_right hB' (mul_nonneg (mul_nonneg hD (ha₀ _)) h₀))

variable (p : Scale) (G : Grid)

/-- The receiving frequency pays for the discount of the free input.
It suffices to establish the inequality on nonzero carrier tuples. -/
def Gain (n : ℕ) (y : ℤ → ℝ) (d : ℝ) : Prop :=
  ∀ (i : Fin (n+2)) (k : Fin (n+2) → ℤ), (∀ l, l ≠ i → y (k l) ≠ 0) →
    energyRate p.L (G.freq (∑ l, k l)) ≤ d * energyDiscount p.L (G.freq (k i))

theorem gain_plain (n : ℕ) (y : ℤ → ℝ) : p.Gain G n y (p.L^4) := by
  intro i k _
  have hL := p.pos
  calc
    _ ≤ 1/p.L := rate_le p.one_le _
    _ = p.L^4 * (1/p.L^5) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (discount_bounds p.one_le _).1 (by positivity)

theorem gain_pair (hy : ∀ j, |G.freq j| ≠ 1 → y j = 0) : p.Gain G 0 y (1/p.L) := by
  intro i k hk
  apply rate_discount_shift p.large
  rw [Fin.sum_univ_two,G.freq_add]
  fin_cases i
  · change |G.freq (k 0) - (G.freq (k 0) + G.freq (k 1))| = 1
    rw [show G.freq (k 0)-(G.freq (k 0)+G.freq (k 1)) = -G.freq (k 1) by abel, abs_neg]
    exact Classical.byContradiction fun h => hk 1 (by decide) (hy _ h)
  · change |G.freq (k 1) - (G.freq (k 0) + G.freq (k 1))| = 1
    rw [show G.freq (k 1)-(G.freq (k 0)+G.freq (k 1)) = -G.freq (k 0) by abel, abs_neg]
    exact Classical.byContradiction fun h => hk 0 (by decide) (hy _ h)

end GsqgSingular.FirstGraph.Scale
