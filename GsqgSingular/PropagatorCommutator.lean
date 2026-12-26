module

public import GsqgSingular.PropagatorGenerator
public import GsqgSingular.PropagatorVertical

@[expose] public section

/-! # Removing the multiplication phase on every vertical component

Leibniz's rule splits off exactly the multiple of the highest derivative
by the undifferentiated shear. The remaining part has a bound involving
only lower orders and grows at most linearly in B.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Horizontal Horizontal.VerticalJet

variable {ε α B : ℝ} {φ : ℝ → ℝ} {M j : ℕ} (w : StripProfile α ε φ)

include w in
theorem product_remainder (u v : Jet (domain ε) M) (hj : j ≤ M) :
    ‖component _ M j (prodCLM _ M v u) - coord _ M 0 v * component _ M j u‖ ≤
      2^M * ‖v‖ * ∑ i ∈ Finset.range j, ‖component _ M i u‖ := by
  have he : prodCLM _ M v u = prodCLM _ M u v := by
    obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
    apply coord_zero_injective _ M hl hd
    rw [coord_zero_prod,coord_zero_prod,mul_comm]
  have hl : component _ M j (prodCLM _ M v u) =
      (∑ i ∈ Finset.range j, (j.choose i:ℂ) •
        (component _ M i u * component _ M (j-i) v)) +
        coord _ M 0 v * component _ M j u := by
    rw [he,component_eq _ _ hj,coord_prod]
    dsimp only
    rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_smul,Nat.sub_self,
      component_eq _ _ (Nat.zero_le M),component_eq _ _ hj,mul_comm (coord _ _ _ u)]
    rfl
  rw [hl,add_sub_cancel_right,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hc : (j.choose i:ℝ) ≤ 2^M := by
    exact_mod_cast (Nat.choose_le_two_pow j i).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  rw [norm_smul,Complex.norm_natCast,mul_comm (component _ _ i u),mul_assoc]
  exact mul_le_mul hc ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (norm_component_le _ _ _ _) (norm_nonneg _))) (norm_nonneg _) (by positivity)

def commutatorBound (M : ℕ) := 2^M * (‖w.shearJet M‖ + ‖w.heightJet M‖)

theorem commutatorBound_nonneg (M : ℕ) : 0 ≤ w.commutatorBound M := by
  unfold commutatorBound
  positivity

theorem shear_remainder (u : Jet (domain ε) M) (hj : j ≤ M) (hB : 0 ≤ B) :
    ‖component _ M j (prodCLM _ M (w.velocity M B) u) -
      coord _ M 0 (w.velocity M B) * component _ M j u‖ ≤
      w.commutatorBound M * (1+B) * lowerNorm φ u j := by
  have hl : (∑ i ∈ Finset.range j, ‖component _ M i u‖) ≤ lowerNorm φ u j := by
    cases j with
    | zero => simpa using lowerNorm_nonneg φ u 0
    | succ j => simp [lowerNorm]
  refine (w.product_remainder u _ hj).trans (mul_le_mul ?_ hl
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (w.commutatorBound_nonneg _)
      (by positivity)))
  rw [commutatorBound,mul_assoc]
  exact mul_le_mul_of_nonneg_left (w.velocity_norm_le M hB) (by positivity)

def angular (_w : StripProfile α ε φ) (k B : ℝ) (y : domain ε) :=
  -(k * (Band.U (Band.density φ) (α-1) y + B*y))

theorem speed_algebra (k B : ℝ) (j : ℕ) (u n : Jet (domain ε) M) (y : domain ε) :
    jetSpeed j y u (w.generatorCLM M k B u + (Complex.I*k) • n) (w.angular k B y) ≤
      (‖component _ M j n‖ + ‖component _ M j (w.kernel M k u)‖ +
        ‖component _ M j (prodCLM _ M (w.velocity M B) u) -
          coord _ M 0 (w.velocity M B) * component _ M j u‖) * |k| := by
  let D := component (domain ε) M j
  let e := D (prodCLM _ M (w.velocity M B) u) - coord _ M 0 (w.velocity M B) * D u
  have he : jetSpeed j y u (w.generatorCLM M k B u + (Complex.I*k) • n) (w.angular k B y) =
      ‖(D n + D (w.kernel M k u) - e) y * (Complex.I*k)‖ := by
    change ‖D (w.generatorCLM M k B u + (Complex.I*k) • n) y -
      w.angular k B y • (Complex.I * D u y)‖ = _
    simp only [generatorCLM,smul_apply,sub_apply,
      map_add,map_smul,map_sub,add_apply,e,mul_apply,velocity_apply,smul_eq_mul,
      angular,Complex.real_smul]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (le_trans (ContinuousMap.norm_coe_le_norm _ _) ?_)
    (abs_nonneg _)
  exact (_root_.norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

end GsqgSingular.Propagator.StripProfile
