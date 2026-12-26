/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandHilbert

@[expose] public section

/-!
# The pencil D + t K⁻¹

The positive root is obtained directly from the order on real forms.
A scalar rank-one correction is used only to prove attainment and
simplicity at the boundary of the positive cone.
-/

noncomputable section
open scoped InnerProductSpace
namespace GsqgSingular.Band.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A H K : Bilin E}

theorem diag_bound (A : Bilin E) (x : E) : |A x x| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq, mul_assoc] using A.le_opNorm₂ x x

theorem coercive_bound (h : IsCoercive H) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ H x x := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun x => by rw [sq, ← mul_assoc]; exact h x⟩

theorem coercive_nonneg (h : IsCoercive H) (x : E) : 0 ≤ H x x := by
  obtain ⟨c,hc,h⟩ := coercive_bound h
  exact le_trans (by positivity) (h x)

theorem coercive_pos (h : IsCoercive H) {x : E} (hx : x ≠ 0) : 0 < H x x := by
  obtain ⟨c,hc,h⟩ := coercive_bound h
  exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (h x)

def shift (A H : Bilin E) (t : ℝ) : Bilin E := A + t • H

theorem shift_apply (A H : Bilin E) (t : ℝ) (x y : E) :
    shift A H t x y = A x y + t * H x y := rfl

theorem shift_symm (ha : Symm A) (hh : Symm H) (t : ℝ) : Symm (shift A H t) :=
  fun x y => by rw [shift_apply, shift_apply, ha x y, hh x y]

theorem first_shift (hH : IsCoercive H) (hn : ∃ x, A x x < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ x, 0 ≤ shift A H t x x) ∧
      ∀ c : ℝ, (∀ x, c * ‖x‖ ^ 2 ≤ shift A H t x x) → c ≤ 0 := by
  let S := {t : ℝ | ∀ x : E, 0 ≤ shift A H t x x}
  obtain ⟨a,ha,hb⟩ := coercive_bound hH
  have hS : S.Nonempty := by
    refine ⟨‖A‖ / a, fun x => ?_⟩
    rw [shift_apply]
    have hl := mul_le_mul_of_nonneg_left (hb x) (div_nonneg (norm_nonneg A) ha.le)
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at hl
    linarith only [hl, (abs_le.mp (diag_bound A x)).1]
  obtain ⟨u,hu⟩ := hn
  have hp : ∀ t ∈ S, 0 < t := by
    intro t ht
    have h := ht u
    rw [shift_apply] at h
    exact lt_of_not_ge fun h' => h.not_gt (add_neg_of_neg_of_nonpos hu
      (mul_nonpos_of_nonpos_of_nonneg h' (coercive_nonneg hH u)))
  have hL : BddBelow S := ⟨0, fun x hx => (hp x hx).le⟩
  have hi : sInf S ∈ S := by
    intro x
    rw [shift_apply]
    by_cases hx : x = 0
    · simp [hx]
    have he := coercive_pos hH hx
    have h : -A x x / H x x ≤ sInf S := by
      refine le_csInf hS (fun t ht => (div_le_iff₀ he).mpr ?_)
      have hf := ht x
      rw [shift_apply] at hf
      linarith
    linarith [(div_le_iff₀ he).mp h]
  refine ⟨sInf S, hp _ hi, hi, fun c hc => le_of_not_gt fun h => ?_⟩
  let δ := c / (‖H‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have had : sInf S - δ ∈ S := by
    intro x
    have hb' : H x x ≤ (‖H‖ + 1) * ‖x‖ ^ 2 :=
      (le_abs_self _).trans ((diag_bound H x).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
    have h₁ := mul_le_mul_of_nonneg_left hb' hδ.le
    have h₂ : δ * (‖H‖ + 1) = c := div_mul_cancel₀ _ (by positivity)
    rw [← mul_assoc, h₂] at h₁
    have h₃ := hc x
    rw [shift_apply] at h₃ ⊢
    linarith only [h₁,h₃]
  exact (sub_lt_self _ hδ).not_ge (csInf_le hL had)

variable [CompleteSpace E]

/-- Inverse bilinear form supplied by Lax–Milgram. -/
def invForm (hK : IsCoercive K) : Bilin E :=
  J.comp hK.continuousLinearEquivOfBilin.symm.toContinuousLinearMap

def invVec (hK : IsCoercive K) (x : E) := hK.continuousLinearEquivOfBilin.symm x

theorem invForm_apply (hK : IsCoercive K) (x y : E) :
    invForm hK x y = ⟪invVec hK x,y⟫_ℝ := rfl

theorem invVec_spec (hK : IsCoercive K) (x y : E) : K (invVec hK x) y = ⟪x,y⟫_ℝ := by
  rw [← hK.continuousLinearEquivOfBilin_apply]
  simp [invVec]

theorem invForm_eq (hK : IsCoercive K) (x y : E) :
    invForm hK x y = K (invVec hK y) (invVec hK x) := by
  rw [invVec_spec, invForm_apply, real_inner_comm]

theorem invForm_symm (hs : Symm K) (hK : IsCoercive K) : Symm (invForm hK) :=
  fun x y => by rw [invForm_eq, invForm_eq, hs _ _]

theorem invForm_coercive (hK : IsCoercive K) : IsCoercive (invForm hK) := by
  obtain ⟨c,hc,h⟩ := coercive_bound hK
  let P := hK.continuousLinearEquivOfBilin
  let M := ‖P.toContinuousLinearMap‖ + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨c / M ^ 2, by positivity, fun x => ?_⟩
  have hb : ‖x‖ ≤ M * ‖invVec hK x‖ := by
    have h₁ := P.toContinuousLinearMap.le_opNorm (invVec hK x)
    change ‖P (P.symm x)‖ ≤ _ at h₁
    rw [P.apply_symm_apply] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [invForm_eq, mul_assoc, ← sq]
  refine le_trans ?_ (h _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < M ^ 2)]
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hb 2) hc.le
  linarith only [he]

theorem invForm_upper (hK : IsCoercive K) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c * ‖y‖ ^ 2 ≤ K y y) (x : E) : c * invForm hK x x ≤ ‖x‖ ^ 2 := by
  have hi : c * ‖invVec hK x‖ ^ 2 ≤ invForm hK x x := by rw [invForm_eq]; exact h _
  have hu : invForm hK x x ≤ ‖invVec hK x‖ * ‖x‖ := real_inner_le_norm _ _
  have hl : c * ‖invVec hK x‖ ≤ ‖x‖ := by
    obtain hz | hp := (norm_nonneg (invVec hK x)).eq_or_lt
    · rw [← hz, mul_zero]; exact norm_nonneg x
    exact le_of_mul_le_mul_right (by linarith only [hi,hu]) hp
  linarith only [mul_le_mul_of_nonneg_left hu hc.le,
    mul_le_mul_of_nonneg_right hl (norm_nonneg x)]

theorem invForm_lower (hs : Symm K) (hK : IsCoercive K) (x e : E) :
    ⟪e,x⟫_ℝ ^ 2 ≤ K e e * invForm hK x x := by
  by_cases he : e = 0
  · simp [he]
  have hp := coercive_pos hK he
  have h := coercive_nonneg hK (invVec hK x - (⟪e,x⟫_ℝ / K e e) • e)
  rw [sub_sq K hs, ← invForm_eq hK x x, hs e (invVec hK x), invVec_spec, real_inner_comm e x] at h
  field_simp at h
  linarith only [h]

theorem pencil_minimum {e : E} {g γ : ℝ} (hs : Symm A) (hh : Symm H)
    (hc : IsCoercive H) (hn : ∃ x, A x x < 0) (hg : 0 < g) (hγ : 0 < γ)
    (hgap : ∀ x, γ * ‖x‖ ^ 2 ≤ A x x + g * ⟪e,x⟫_ℝ ^ 2) :
    ∃ (t : ℝ) (v : E), 0 < t ∧ ⟪e,v⟫_ℝ = 1 ∧ (∀ x, 0 ≤ shift A H t x x) ∧
      (∀ y, shift A H t v y = 0) ∧
      ∀ x, shift A H t x x = 0 ↔ x = ⟪e,x⟫_ℝ • v := by
  obtain ⟨t,ht,hnn,hl⟩ := first_shift hc hn
  have hgap' (x : E) : γ * ‖x‖ ^ 2 ≤ shift A H t x x + g * ⟪e,x⟫_ℝ ^ 2 := by
    rw [shift_apply]
    exact (hgap x).trans (add_le_add (le_add_of_nonneg_right
      (mul_nonneg ht.le (coercive_nonneg hc x))) le_rfl)
  obtain ⟨v,hv,hz,hu⟩ := rank_one_minimum (shift_symm hs hh t) hnn hl hg hγ hgap'
  exact ⟨t,v,ht,hv,hnn,hz,hu⟩

end GsqgSingular.Band.Hilbert
