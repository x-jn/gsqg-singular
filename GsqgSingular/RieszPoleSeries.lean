/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPoleProjection
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# The Laurent expansion in operator norm

On the punctured disc the resolvent is a genuine inverse. A geometric
series in the reduced inverse gives its regular part. The singular term
is a nonzero projection of rank one.
-/

noncomputable section
namespace GsqgSingular.Riesz

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {S A P R : F →L[ℂ] F} {z w : ℂ}

theorem spectralShift_add (S : F →L[ℂ] F) (z w : ℂ) :
    spectralShift S (z+w) = spectralShift S z + w • 1 := by
  simp only [spectralShift,map_add,Algebra.algebraMap_eq_smul_one]
  abel

theorem Residue.left (h : Residue A P R) (hw : w ≠ 0) :
    (A + w • 1) * (w⁻¹ • P + R) = 1 - (-w) • R := by
  rw [add_mul,mul_add,h.2.2.2.2.2.1,mul_smul_comm,h.2.1,smul_zero,zero_add,
    smul_mul_assoc,one_mul,smul_add,smul_inv_smul₀ hw,neg_smul]
  abel

theorem Residue.right (h : Residue A P R) (hw : w ≠ 0) :
    (w⁻¹ • P + R) * (A + w • 1) = 1 - (-w) • R := by
  rw [mul_add,add_mul,h.2.2.2.2.2.2,smul_mul_assoc,h.2.2.1,smul_zero,zero_add,
    mul_smul_comm,mul_one,smul_add,smul_inv_smul₀ hw,neg_smul]
  abel

variable [CompleteSpace F]

theorem Residue.laurent (h : Residue (spectralShift S z) P R) (hw : w ≠ 0)
    (hn : ‖w‖ * ‖R‖ < 1) :
    z+w ∈ resolventSet ℂ S ∧
    HasSum (fun n : ℕ => (-w)^n • R^(n+1)) (resolvent S (z+w) - w⁻¹ • P) := by
  let X := (-w) • R
  let V := ∑' n : ℕ, X^n
  let B := w⁻¹ • P + R
  have hx : ‖X‖ < 1 := by unfold X; rwa [norm_smul,norm_neg]
  have hv : (1-X)*V = 1 := mul_neg_geom_series X hx
  have hv' : V*(1-X) = 1 := geom_series_mul_neg X hx
  have hl : spectralShift S (z+w) * (B*V) = 1 := by
    rw [← mul_assoc,spectralShift_add,h.left hw]
    exact hv
  have hr : (V*B) * spectralShift S (z+w) = 1 := by
    rw [mul_assoc,spectralShift_add,h.right hw]
    exact hv'
  have hs : z+w ∈ resolventSet ℂ S :=
    spectrum.mem_resolventSet_of_left_right_inverse hl hr
  have he : resolvent S (z+w) = B*V :=
    (spectrum.resolvent_eq_iff_mul_left_eq_one hs).mpr hl
  have hp : P*V = P := by
    have h₁ : P*(1-X) = P := by
      unfold X
      rw [mul_sub,mul_one,mul_smul_comm,h.2.2.2.2.1,smul_zero,sub_zero]
    calc
      P*V = P*(1-X)*V := by rw [h₁]
      _ = P := by rw [mul_assoc,hv,mul_one]
  refine ⟨hs,?_⟩
  rw [he,show B*V = w⁻¹ • P + R*V by unfold B; rw [add_mul,smul_mul_assoc,hp],
    add_sub_cancel_left]
  have hg : HasSum (fun n : ℕ => R*X^n) (R*V) :=
    (summable_geometric_of_norm_lt_one hx).hasSum.mul_left R
  exact hg.congr_fun fun n => by
    unfold X
    rw [smul_pow,mul_smul_comm,pow_succ']

def SimplePole (S : F →L[ℂ] F) (z : ℂ) : Prop :=
  SimpleEigen S z ∧ ∃ P R : F →L[ℂ] F, Residue (spectralShift S z) P R ∧
  (∃ x ≠ 0, P x = x ∧ ∀ y, ∃ c : ℂ, P y = c • x) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → z+w ∈ resolventSet ℂ S ∧
    HasSum (fun n : ℕ => (-w)^n • R^(n+1)) (resolvent S (z+w) - w⁻¹ • P)

theorem simplePole_of_split (hs : SimpleEigen S z) (hp : SplitShift S z) :
    SimplePole S z := by
  obtain ⟨P,R,h⟩ := residue_exists hs hp
  refine ⟨hs,P,R,h,h.rank_one hs.1,1/(‖R‖+1),by positivity,fun w hw hn => ?_⟩
  exact h.laurent hw (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg w))
    ((lt_div_iff₀ (by positivity : 0 < ‖R‖+1)).mp hn))

end GsqgSingular.Riesz
