/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetShift

@[expose] public section

/-!
# A summable cutoff commutator for an actual graph-kernel tuple

The difference is taken before Fourier summation. It includes the
vertical derivatives of the kernel output. The factor d / Δ appears
once for the entire tuple, and the marked degree may be absorbed in
a fixed exponential. All frequencies are retained, including zero.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped GraphKernel MeasureTheory

variable {ι : Type*} [Fintype ι] {m a : ℕ} {K ρ B d Δ Ω : ℝ}
    {G : Grid} {C : ℤ → ℂ}

def tupleBase (T : Tuple ι m) :=
  (m+1:ℝ) * (Fintype.card ι+1:ℝ)^m *
    (T.c * T.Q * 8^Fintype.card ι * ∏ l, A T.ω (T.k l) (T.u l)) *
    ∫ z, GraphKernel.majorant T.α z ∂GraphKernel.strip

def tupleScale (T : Tuple ι m) (a : ℕ) (K ρ Ω d : ℝ) :=
  multiplier a K ρ (∑ i, T.k i) * Ω^(m + Fintype.card ι) * (d*T.ω) * tupleBase T

theorem tupleBase_nonneg (T : Tuple ι m) : 0 ≤ tupleBase T := by
  have hQ := T.profile.nonneg
  have hc := T.hc
  have hp : 0 ≤ ∏ l, A T.ω (T.k l) (T.u l) :=
    Finset.prod_nonneg fun _ _ => A_nonneg T.scale _ _
  have hi : 0 ≤ ∫ z, GraphKernel.majorant T.α z ∂GraphKernel.strip :=
    integral_nonneg (GraphKernel.majorant_nonneg _)
  unfold tupleBase
  positivity

theorem tupleScale_nonneg (T : Tuple ι m) (a : ℕ) (K ρ : ℝ)
    (hΩ : 1 ≤ Ω) (hd : 1 ≤ d) : 0 ≤ tupleScale T a K ρ Ω d :=
  mul_nonneg (mul_nonneg (mul_nonneg (mult_pos _ _ _ _).le
    (pow_nonneg (zero_le_one.trans hΩ) _))
    (mul_nonneg (zero_le_one.trans hd) T.scale)) (tupleBase_nonneg T)

variable [DecidableEq ι] [Nonempty ι]

def tupleDifference (T : Tuple ι m) (G : Grid) (C : ℤ → ℂ) (j : ι → ℕ) (v : ι → ℤ) :
    Horizontal.VerticalJet.Jet (Horizontal.VerticalJet.domain T.ε) m :=
  jointCoefficient C j v • ((T.shift (jointShift G v)).output - T.output)

def tupleCost (T : Tuple ι m) (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ)
    (j : ι → ℕ) (v : ι → ℤ) :=
  let x := (∑ i, T.k i) + ∑ i, jointShift G v i
  multiplier a K ρ x * A T.ω x (tupleDifference T G C j v)

theorem tupleCost_nonneg (T : Tuple ι m) (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ)
    (j : ι → ℕ) (v : ι → ℤ) : 0 ≤ tupleCost T G a K ρ C j v :=
  mul_nonneg (mult_pos _ _ _ _).le (A_nonneg T.scale _ _)

theorem tupleCost_le (T : Tuple ι m) (hΩ : 1 ≤ Ω) (h : T.ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hd : 1 ≤ d)
    (hχ : ∀ r, T.χ r ≠ 0 → |r| ≤ d)
    (G : Grid) (a : ℕ) (C : ℤ → ℂ) (j : ι → ℕ) (v : ι → ℤ) :
    tupleCost T G a K ρ C j v ≤
      tupleScale T a K ρ Ω d * shiftMoment G (shiftWindows G (a+m+1) K ρ C j) v := by
  let ξ := jointShift G v
  let k := ∑ i, T.k i
  have h₁ := T.shift_total hd hχ ξ
  simp only [Pi.add_apply,Finset.sum_add_distrib] at h₁
  have h₂ := window_factor T.scale hΩ h hK hρ hd a m k G C j v
  unfold tupleCost tupleDifference
  dsimp only
  rw [A_smul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (mult_pos _ _ _ _).le (norm_nonneg _))).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right h₂ (tupleBase_nonneg T)
  unfold tupleScale tupleBase
  unfold tupleBase at h₃
  dsimp only [k,ξ] at *
  convert h₃ using 1 <;> ring

theorem tuple_commutator (T : Tuple ι m) (hΩ : 1 ≤ Ω) (h : T.ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 0 < Δ) (hd : 1 ≤ d)
    (hχ : ∀ r, T.χ r ≠ 0 → |r| ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (j : ι → ℕ) :
    let F := tupleCost T G a K ρ C j
    let J := ∑ i, j i
    Summable F ∧
    ∑' v, F v ≤ tupleScale T a K ρ Ω d * ((J:ℝ) * Δ⁻¹ * B^J) ∧
    tupleScale T a K ρ Ω d * ((J:ℝ) * Δ⁻¹ * B^J) ≤
      multiplier a K ρ (∑ i, T.k i) * Ω^(m + Fintype.card ι) * T.ω *
        tupleBase T * (d/Δ) * (2*B)^J := by
  intro F J
  rw [div_eq_mul_inv] at hb'
  obtain ⟨hs,ht⟩ := joint_moment hK hρ (inv_pos.mpr hΔ).le hc hb hc' hb' j
  have hn := tupleScale_nonneg T a K ρ hΩ hd
  have hh := tupleCost_le T hΩ h hK hρ hd hχ G a C j
  have hsum := hs.mul_left (tupleScale T a K ρ Ω d)
  have hF := Summable.of_nonneg_of_le (tupleCost_nonneg T G a K ρ C j) hh hsum
  refine ⟨hF,(hF.tsum_le_tsum hh hsum).trans ?_,?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ht hn
  · have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
    have hJ : (J:ℝ) ≤ 2^J := by exact_mod_cast J.lt_two_pow_self.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJ (inv_pos.mpr hΔ).le) (pow_nonneg hB _)) hn).trans_eq ?_
    rw [tupleScale,mul_pow,div_eq_mul_inv]
    ring

end GsqgSingular.PacketBudget
