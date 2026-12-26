/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTuple
public import GsqgSingular.PacketBudgetPush

@[expose] public section

/-!
# The signed-lattice commutator with a time supremum inside the sum

All shifts are grouped by their actual output index. The optional
scalar b(t) permits normalization by a prescribed time envelope. The
constant R bounds the unshifted graph-kernel factors, including the
scale conversion, before insertion of any cutoff frequencies.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Type*} [Nonempty S] {m a : ℕ} {K ρ B d Δ Ω R : ℝ}
    {G : Grid} {C : ℤ → ℂ}

def totalShift (p : ℤ) (v : ι → ℤ) := p + ∑ i, v i

theorem tuple_peak (T : S → Tuple ι m) (b : S → ℂ)
    (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 0 < Δ) (hd : 1 ≤ d)
    (hχ : ∀ t r, (T t).χ r ≠ 0 → |r| ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hR : ∀ t, ‖b t‖ * tupleScale (T t) a K ρ Ω d ≤ R)
    (p : ℤ) (hp : ∀ t, ∑ i, (T t).k i = G.freq p) (j : ι → ℕ) :
    let X := fun t v => b t • tupleDifference (T t) G C j v
    let F := jetPeak G a K ρ (fun t => (T t).ω) (totalShift p) X
    let J := ∑ i, j i
    (∀ t, Summable fun v => ‖X t v‖) ∧
    (∀ n, BddAbove (Set.range fun t =>
      A (T t).ω (G.freq n) (pushValue (totalShift p) (X t) n))) ∧
    Summable F ∧ ∑' n, F n ≤ R * ((J:ℝ) * Δ⁻¹ * B^J) ∧
    ∀ t x,
      let U := fun v => GraphKernel.phase (G.freq (totalShift p v)*x) • X t v
      Summable U ∧ HasSum (fun n =>
        GraphKernel.phase (G.freq n*x) • pushValue (totalShift p) (X t) n) (∑' v, U v) := by
  intro X F J
  rw [div_eq_mul_inv] at hb'
  let Y := shiftMoment G (shiftWindows G (a+m+1) K ρ C j)
  obtain ⟨hs,ht⟩ := joint_moment hK hρ (inv_pos.mpr hΔ).le hc hb hc' hb' j
  have h₀ : 0 ≤ R := by
    obtain ⟨t⟩ := ‹Nonempty S›
    exact (mul_nonneg (norm_nonneg _) (tupleScale_nonneg (T t) a K ρ hΩ hd)).trans (hR t)
  have hY (v) : 0 ≤ Y v := mul_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => windowCost_nonneg _ _ _ _ _ _)
  have hX (t : S) (v : ι → ℤ) :
      gridWeight G a K ρ (totalShift p v) * A (T t).ω (G.freq (totalShift p v)) (X t v) ≤
        R * Y v := by
    have he : G.freq (totalShift p v) =
        (∑ i, (T t).k i) + ∑ i, jointShift G v i := by
      rw [totalShift,G.freq_add,G.freq_sum,hp t]
      rfl
    have hh := tupleCost_le (T t) hΩ (h t) hK hρ hd (hχ t) G a C j v
    unfold X gridWeight
    rw [he,A_smul,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hh (norm_nonneg (b t))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR t) (hY v)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := push_peak (D := fun t => domain (T t).ε) (X := X)
    hK hρ (fun t => (T t).scale) (totalShift p) (hs.mul_left R) hX
  refine ⟨h₁,h₂,h₃,h₄.trans ?_,fun t x => push_series G (totalShift p) (h₁ t) x⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht h₀

end GsqgSingular.PacketBudget
