/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.HyperplaneResolvent

@[expose] public section

/-!
# A real resolvent estimate from a signed lower bound for the squared system

If K is positive and D(Ky,Ky) ≥ τ K(y,y), the relevant denominator
is ζ²+κ²τ. This works for τ negative and for an arbitrarily small
positive growth rate at the selected mode.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Hyperplane (Pair pairRotation generator Symmetric shift ShiftBound)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D K : E →L[ℝ] E} {ζ κ c τ M : ℝ}

def squaredGap (D K : E →L[ℝ] E) (c τ : ℝ) : Prop :=
  (∀ y, c * ‖y‖^2 ≤ ⟪K y,y⟫) ∧ (∀ y, τ * ⟪K y,y⟫ ≤ ⟪D (K y),K y⟫)

theorem squaredGap.fst (h : squaredGap D K c τ) (hc : 0 < c)
    (hs : Symmetric K) (hk : ‖K‖ ≤ M) (hg : 0 < ζ^2+κ^2*τ) (y : E) :
    (ζ^2+κ^2*τ)*c * ‖K y‖ ≤ M * ‖ζ^2 • K y + κ^2 • K (D (K y))‖ := by
  have hM := (norm_nonneg K).trans hk
  let z := ζ^2 • K y + κ^2 • K (D (K y))
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  have hi : (ζ^2+κ^2*τ)*c * ‖y‖ ≤ ‖z‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
    refine le_trans ?_ (real_inner_le_norm z y)
    unfold z
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hs (D (K y)) y]
    linarith only [mul_le_mul_of_nonneg_left (h.1 y) hg.le,
      mul_le_mul_of_nonneg_left (h.2 y) (sq_nonneg κ)]
  exact (mul_le_mul_of_nonneg_left (K.le_of_opNorm_le hk y) (mul_nonneg hg.le hc.le)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hi hM)

theorem squaredGap.snd (h : squaredGap D K c τ)
    (hk : ‖K‖ ≤ M) (hg : 0 < ζ^2+κ^2*τ) (y : E) :
    (ζ^2+κ^2*τ)*c * ‖y‖ ≤ M * ‖ζ^2 • y + κ^2 • D (K y)‖ := by
  let z := ζ^2 • y + κ^2 • D (K y)
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  refine le_trans (b:=⟪z,K y⟫) ?_ ?_
  · unfold z
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm (K y) y]
    linarith only [mul_le_mul_of_nonneg_left (h.1 y) hg.le,
      mul_le_mul_of_nonneg_left (h.2 y) (sq_nonneg κ)]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (K.le_of_opNorm_le hk y) (norm_nonneg z)).trans_eq (by unfold z; ring))

def signedGenerator (D K : E →L[ℝ] E) (κ : ℝ) :=
  generator (pairRotation E) κ (Hyperplane.block D K)

theorem square_first (D K : E →L[ℝ] E) (κ ζ : ℝ) (x : Pair E) :
    (ζ^2 • x - signedGenerator D K κ (signedGenerator D K κ x)).fst =
      ζ^2 • x.fst + κ^2 • K (D x.fst) := by
  change ζ^2 • x.fst - κ • K (κ • -(D x.fst)) = _
  rw [map_smul,map_neg,smul_smul,smul_neg,sub_neg_eq_add,sq κ]

theorem square_second (D K : E →L[ℝ] E) (κ ζ : ℝ) (x : Pair E) :
    (ζ^2 • x - signedGenerator D K κ (signedGenerator D K κ x)).snd =
      ζ^2 • x.snd + κ^2 • D (K x.snd) := by
  change ζ^2 • x.snd - κ • -(D (κ • K x.snd)) = _
  rw [map_smul,smul_neg,smul_smul,sub_neg_eq_add,sq κ]

theorem squaredGap.bound (h : squaredGap D K c τ) (hc : 0 < c)
    (hs : Symmetric K) (hk : ‖K‖ ≤ M) (sur : Function.Surjective K)
    (hg : 0 < ζ^2+κ^2*τ) (x : Pair E) :
    (ζ^2+κ^2*τ)*c * ‖x‖ ≤
      M * ‖ζ^2 • x - signedGenerator D K κ (signedGenerator D K κ x)‖ := by
  have hM := (norm_nonneg K).trans hk
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_pow M,WithLp.prod_norm_sq_eq_of_L2,
    square_first,square_second,mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,← mul_pow]
  refine add_le_add ?_ (pow_le_pow_left₀ (by positivity) (h.snd hk hg x.snd) 2)
  obtain ⟨y,hy⟩ := sur x.fst
  rw [← hy]
  exact pow_le_pow_left₀ (by positivity) (h.fst hc hs hk hg y) 2

theorem squaredGap.real_shift (h : squaredGap D K c τ) (hc : 0 < c)
    (hs : Symmetric K) (hd : ‖D‖ ≤ M) (hk : ‖K‖ ≤ M) (sur : Function.Surjective K)
    (hg : 0 < ζ^2+κ^2*τ) (x : Pair E) :
    ‖x‖ ≤ M*(|ζ|+|κ| * M)/((ζ^2+κ^2*τ)*c) * ‖shift (signedGenerator D K κ) ζ x‖ := by
  let A := signedGenerator D K κ
  let y := shift A ζ x
  have hM := (norm_nonneg K).trans hk
  have hA : ‖A‖ ≤ |κ| * M :=
    (Hyperplane.generator_norm _ _ _).trans
      (mul_le_mul_of_nonneg_left (Hyperplane.block_norm hd hk) (abs_nonneg _))
  have he : ζ^2 • x - A (A x) = ζ • y + A y := by
    unfold y
    rw [Hyperplane.shift_apply,map_sub,map_smul,smul_sub,smul_smul,sq,sub_add_sub_cancel]
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg hc),mul_comm ‖x‖]
  have hb := h.bound hc hs hk sur hg x
  change _ ≤ M * ‖ζ^2 • x - A (A x)‖ at hb
  rw [he] at hb
  refine hb.trans (le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM) ?_)
  have hu := A.le_of_opNorm_le hA y
  rw [norm_smul,Real.norm_eq_abs,mul_assoc M,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hM

theorem squaredGap.shift_bound [CompleteSpace E] (h : squaredGap D K c τ) (hc : 0 < c)
    (hd' : Symmetric D) (hs : Symmetric K) (hd : ‖D‖ ≤ M) (hk : ‖K‖ ≤ M)
    (sur : Function.Surjective K) (hg : 0 < ζ^2+κ^2*τ) :
    ShiftBound (signedGenerator D K κ) ζ (M*(|ζ|+|κ| * M)/((ζ^2+κ^2*τ)*c)) := by
  have hM := (norm_nonneg K).trans hk
  apply Hyperplane.shift_inverse (Hyperplane.block_symmetric hd' hs)
    (by positivity) (h.real_shift hc hs hd hk sur hg)
  have hg' : 0 < (-ζ)^2+κ^2*τ := by rwa [neg_sq]
  simpa only [neg_sq,abs_neg,signedGenerator] using h.real_shift hc hs hd hk sur hg'

end GsqgSingular.Riesz
