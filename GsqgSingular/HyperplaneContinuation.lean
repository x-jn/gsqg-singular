module

public import GsqgSingular.Hyperplane

@[expose] public section

/-!
# Comparison across the two intervals of `ev:select`

The terminal constraint descends to any intermediate time by comparison
with a late solution having the same source and terminal bracket. This
also covers the principal wave, whose final bracket is nonzero.
-/

noncomputable section
namespace GsqgSingular.Hyperplane.Evolution

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t b N e u : ℝ} {S : Evolution E a t b}
variable {X Y Z F : ℝ → E}

theorem Orbit.sub_same (hX : S.Orbit F X) (hZ : S.Orbit F Z) :
    S.Orbit 0 (X - Z) := by
  refine ⟨hX.1.sub hZ.1, ?_⟩
  filter_upwards [hX.2, hZ.2] with r hx hz hr
  refine ((hx hr).sub (hz hr)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.zero_apply, map_sub, add_zero, add_sub_add_right_eq_sub]

/-- For equal forcing it suffices to match brackets at the final time. -/
theorem Orbit.match_earlier (hY : S.Orbit 0 Y) (hX : S.Orbit F X) (hZ : S.Orbit F Z)
    (hmatch : bracket S.J (Y t) (X t) = bracket S.J (Y t) (Z t)) (hu : u ∈ Icc a t) :
    bracket S.J (Y u) (X u) = bracket S.J (Y u) (Z u) :=
  (orbit_target hY hX hmatch hu).trans (orbit_target hY hZ rfl hu).symm

/-- The homogeneous propagation estimate on the late window. -/
theorem comparison (hB : S.Bounds N) (hX : S.Orbit F X) (hZ : S.Orbit F Z)
    (hterminal : S.NonnegOnPlane t (Y t))
    (hmatch : bracket S.J (Y t) (X t) = bracket S.J (Y t) (Z t))
    (hu : u ∈ Icc a t) :
    ‖X u - Z u‖ ≤ Real.sqrt (factor b N) * (‖X a‖ + ‖Z a‖) := by
  have hz : bracket S.J (Y t) ((X - Z) t) = 0 := by
    rw [Pi.sub_apply, bracket, inner_sub_right]
    exact sub_eq_zero.mpr hmatch
  exact (forward hB (hX.sub_same hZ) (hterminal _ hz) (left_mem_Icc.mpr (hu.1.trans hu.2))
    hu hu.1).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _))

variable [CompleteSpace E]

/-- The estimate on the early interval uses only the size of the late
comparison path at the junction and the early forcing. -/
theorem early_bound (hB : S.Bounds N) (hY : S.Orbit 0 Y)
    (hy : Y t ≠ 0) (hterminal : S.NonnegOnPlane t (Y t)) (hX : S.Orbit F X)
    (hline : ∃ c : ℝ, X a = c • S.J.op (Y a))
    (he : e ∈ Icc a t) (hF : IntervalIntegrable F volume a e)
    (hZ : (S.restrict he.1 le_rfl).Orbit F Z)
    (hmatch : bracket S.J (Y t) (X t) = bracket S.J (Y t) (Z t))
    (hu : u ∈ Icc a e) :
    ‖X u‖ ≤ 6 * factor b N * Real.sqrt (factor b N) *
      (‖Z e‖ + ∫ r in a..e, ‖F r‖) := by
  have hye := hY.nonzero hy he
  have hbr := (hY.restrict he.1 le_rfl he.2).match_earlier
    (hX.restrict he.1 le_rfl he.2) hZ hmatch (left_mem_Icc.mpr he.2)
  have h := orbit_bound (hB.restrict le_rfl he.2) (hY.restrict le_rfl he.2 he.1) hye
    (nonneg_earlier (S := S) hB.pos.le hY hterminal he) (hX.restrict le_rfl he.2 he.1)
    hF hbr hline hu
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
    (mul_nonneg (mul_nonneg (by norm_num) hB.factor_nonneg) (Real.sqrt_nonneg _)))
  rw [div_le_iff₀ (norm_pos_iff.mpr hye), mul_comm]
  exact abs_bracket_le _ _ _

/-- The resulting late-time error bound with all constants explicit. -/
theorem late_bound (hB : S.Bounds N) (hY : S.Orbit 0 Y)
    (hy : Y t ≠ 0) (hterminal : S.NonnegOnPlane t (Y t)) (hX : S.Orbit F X)
    (hline : ∃ c : ℝ, X a = c • S.J.op (Y a))
    (he : e ∈ Icc a t) (hF : IntervalIntegrable F volume a e)
    (hZ : (S.restrict he.1 le_rfl).Orbit F Z)
    (hmatch : bracket S.J (Y t) (X t) = bracket S.J (Y t) (Z t))
    (hu : u ∈ Icc e t) :
    ‖X u - Z u‖ ≤ Real.sqrt (factor b N) *
      (6 * factor b N * Real.sqrt (factor b N) * (‖Z e‖ + ∫ r in a..e, ‖F r‖) + ‖Z e‖) := by
  have hearly := early_bound hB hY hy hterminal hX hline he hF hZ hmatch
    (right_mem_Icc.mpr he.1)
  exact (comparison (hB.restrict he.1 le_rfl) (hX.restrict he.1 le_rfl he.2)
    hZ (Y := Y) hterminal hmatch hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add hearly le_rfl) (Real.sqrt_nonneg _))

end GsqgSingular.Hyperplane.Evolution
