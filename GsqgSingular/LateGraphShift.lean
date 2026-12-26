/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSynthesis
public import GsqgSingular.Horizontal.LatticeInput

@[expose] public section

/-!
# Exact mode translations on the complete capped jet lattice

The estimate keeps the time supremum inside each lattice summand.
A horizontal shift of ξ costs the scalar weight P(ξ)^m exp(ρ₀ m_K(ξ)).
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 580000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped PacketBudget

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ} {K ρ : ℝ}

structure Admissible (W : Weights T) (K ρ : ℝ) : Prop where
  cap : 0 ≤ K
  radius : 0 ≤ ρ
  scale : ∀ t, W.ω t ≤ 1
  strip : ∀ t, W.ρ t ≤ ρ

theorem A_shift {ω : ℝ} (hω : 0 ≤ ω) (h₁ : ω ≤ 1) (k ξ : ℝ) (u : Jet E m) :
    A ω (k+ξ) u ≤ (1+|ξ|)^m * A ω k u := by
  have hξ : P ω ξ ≤ 1+|ξ| := by simpa only [P,one_mul] using P_mono h₁ ξ
  rw [A,A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (pow_le_pow_left₀ (P_nonneg hω _) (P_le_mul hω k ξ) _).trans ?_
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (P_nonneg hω _) hξ _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.sub_le _ _)))
    (pow_nonneg (P_nonneg hω _) _)

omit [CompactSpace T] in
theorem factor_shift (h : Admissible W K ρ) (k ξ : ℝ) (t : T) :
    (atFreq W (ENNReal.ofReal K) (k+ξ)).factor (k+ξ) t ≤
      Real.exp (ρ * min |ξ| K) * (atFreq W (ENNReal.ofReal K) k).factor k t := by
  have hh := height_add (ENNReal.ofReal K) k ξ
  rw [height_finite h.cap ξ] at hh
  have he := mul_le_mul_of_nonneg_left hh (W.ρ_nonneg t)
  have ha := mul_le_mul_of_nonneg_right (h.strip t) (le_min (abs_nonneg ξ) h.cap)
  rw [factor_eq,factor_eq,← mul_div_assoc,← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [he,ha]))
    (W.w_pos t).le

theorem weight_shift (h : Admissible W K ρ) (k ξ : ℝ) (v : C(T,Jet E m)) :
    weight W (ENNReal.ofReal K) (k+ξ) v ≤
      multiplier m K ρ ξ * weight W (ENNReal.ofReal K) k v := by
  apply Weights.envelope_le _ _ _
    (mul_nonneg (by unfold multiplier; positivity) (weight_nonneg ..))
  intro t
  have hA := A_shift (W.ω_pos t).le (h.scale t) k ξ (v t)
  have hf := factor_shift h k ξ t
  have hx := (atFreq W (ENNReal.ofReal K) k).le_envelope k v t
  refine (mul_le_mul hf hA (A_nonneg (W.ω_pos t).le _ _)
    (mul_nonneg (Real.exp_pos _).le ((atFreq W _ k).factor_pos k t).le)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (show 0 ≤ multiplier m K ρ ξ by
    unfold multiplier; positivity))
  unfold multiplier
  change _ = _ * (_ * A (W.ω t) k (v t))
  ring

namespace Admissible

variable (h : Admissible W K ρ) (u : Space G (ENNReal.ofReal K) W E m) (n : ℤ)

include h in
theorem shift_major (j : ℤ) :
    weight W (ENNReal.ofReal K) (G.freq j) (coeff u (j-n)) ≤
      gridWeight G m K ρ n * weight W (ENNReal.ofReal K) (G.freq (j-n)) (coeff u (j-n)) := by
  have hb := weight_shift h (G.freq (j-n)) (G.freq n) (coeff u (j-n))
  rw [← G.freq_add,sub_add_cancel] at hb
  exact hb

theorem shift_hasSum :
    HasSum (fun j => gridWeight G m K ρ n *
        weight W (ENNReal.ofReal K) (G.freq (j-n)) (coeff u (j-n)))
      (gridWeight G m K ρ n * ‖u‖) :=
  (Equiv.addRight (-n)).hasSum_iff.mpr ((hasSum_weight u).mul_left (gridWeight G m K ρ n))

include h in
theorem shift_finite :
    Capped.Finite G (ENNReal.ofReal K) W (fun j => coeff u (j-n)) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg ..) (h.shift_major u n)
    (shift_hasSum (ρ := ρ) u n).summable

theorem shift_bound :
    ‖(h.shift_finite u n).toSpace‖ ≤ gridWeight G m K ρ n * ‖u‖ := by
  rw [Capped.Finite.norm]
  exact hasSum_le (h.shift_major u n) (Summable.hasSum (h.shift_finite u n))
    (shift_hasSum u n)

def shift (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ) (n : ℤ) :
    Space G (ENNReal.ofReal K) W E m →L[ℂ] Space G (ENNReal.ofReal K) W E m :=
  LinearMap.mkContinuous
    { toFun := fun u => (h.shift_finite u n).toSpace
      map_add' := by
        intro u v
        refine Capped.ext fun j => ?_
        rw [coeff_add,Capped.Finite.coefficient,Capped.Finite.coefficient,
          Capped.Finite.coefficient,coeff_add]
      map_smul' := by
        intro z u
        refine Capped.ext fun j => ?_
        rw [RingHom.id_apply,coeff_smul,Capped.Finite.coefficient,
          Capped.Finite.coefficient,coeff_smul] }
    (gridWeight G m K ρ n) (fun u => h.shift_bound u n)

theorem shift_norm (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ) (n : ℤ) :
    ‖h.shift G E m n‖ ≤ gridWeight G m K ρ n :=
  ContinuousLinearMap.opNorm_le_bound _ (gridWeight_pos ..).le (fun v => h.shift_bound v n)

theorem shift_coeff (j : ℤ) : coeff (h.shift G E m n u) j = coeff u (j-n) :=
  congrFun (h.shift_finite u n).coefficient j

theorem shift_synthesis (x : ℝ) (t : T) :
    synth G (ENNReal.ofReal K) W E m x t (h.shift G E m n u) =
      phase G n x • synth G (ENNReal.ofReal K) W E m x t u := by
  have hs := (Equiv.addRight (-n)).hasSum_iff.mpr
    ((synth_hasSum u x t).const_smul (phase G n x))
  apply (synth_hasSum (h.shift G E m n u) x t).unique
  refine hs.congr_fun fun j => ?_
  change phase G j x • _ = phase G n x • phase G (j-n) x • coeff u (j-n) t
  rw [h.shift_coeff,smul_smul]
  have he : phase G n x * phase G (j-n) x = phase G j x := by
    rw [phase,phase,phase,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
      ← add_mul,← G.freq_add,show n+(j-n)=j by omega]
  rw [he]

end Admissible
end GsqgSingular.LateGraph
