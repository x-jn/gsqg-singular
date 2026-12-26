/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszImageIdentity

@[expose] public section

/-!
# Pointwise convergence and a Lipschitz correction on the closed cell

The Fourier coefficient proof only needs convergence almost everywhere.
Here the translated series is absolutely summable at every point. The
representative on the central diagonal is the one fixed by the planar
kernel. The difference of the two representatives is Lipschitz even
across the origin.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α : ℝ} {z y : Point}

private theorem images_cell (ha : 1 < α) (hb : α < 2) (hz : z ∈ cell) :
    Summable (fun j => balanced α (z + lattice j)) := by
  have hvol : volume cell ≠ 0 := by
    intro he
    have hv := cell_area
    rw [measureReal_def,he,ENNReal.toReal_zero] at hv
    exact (by positivity : (0:ℝ) < (2*π)^2).ne hv
  let _ : NeZero (volume cell) := ⟨hvol⟩
  have he := (ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)).and
    (periodicGreen_summable ha hb)
  obtain ⟨y,hy,hs⟩ := he.exists
  refine ((balanced_diff_sum ha hb hz hy).summable.add hs.of_norm).congr fun j => ?_
  simp

/-- Absolute summability, including the values at all lattice points. -/
theorem periodicGreen_images (ha : 1 < α) (hb : α < 2) (z : Point) :
    Summable (fun j => ‖balanced α (z+lattice j)‖) := by
  obtain ⟨x,hx,k,rfl⟩ := GsqgSingular.Quotient.exists_cell z
  have h := (Equiv.addLeft k).summable_iff.mpr (images_cell ha hb hx).norm
  have he (j : Mode) : lattice (k+j) = lattice k + lattice j := by
    ext <;> simp [lattice,mul_add]
  simpa only [Function.comp_def,Equiv.coe_addLeft,he,add_assoc] using h

/-- The actual difference formula on the entire closed fundamental cell. -/
theorem periodicGreen_diff (ha : 1 < α) (hb : α < 2) (hz : z ∈ cell) (hy : y ∈ cell) :
    periodicGreen α z - periodicGreen α y =
      plane α z - plane α y + ∑' j, otherImages α z y j :=
  ((images_cell ha hb hz).hasSum.sub (images_cell ha hb hy).hasSum).unique
    (balanced_diff_sum ha hb hz hy)

/-- The periodic correction is Lipschitz. Its constant is an absolutely
convergent sum of explicitly given nonnegative numbers. -/
theorem correction_lipschitz (ha : 1 < α) (hb : α < 2) (hz : z ∈ cell) (hy : y ∈ cell) :
    ‖(periodicGreen α z - plane α z) - (periodicGreen α y - plane α y)‖ ≤
      ‖z-y‖ * ∑' j, imageWeight α j := by
  have he : (periodicGreen α z-plane α z) - (periodicGreen α y-plane α y) =
      ∑' j, otherImages α z y j := by linarith only [periodicGreen_diff ha hb hz hy]
  rw [he,← tsum_mul_left]
  have hs := (otherImages_summable ha hb hz hy).norm
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (otherImages_le ha hb hz hy) ((imageWeight_summable ha).mul_left _))

/-- Ordinary small-scale form of the correction estimate. -/
theorem scaled_correction (ha : 1 < α) (hb : α < 2)
    {δ : ℝ} (hd : 0 < δ) (hz : δ • z ∈ cell) (hy : δ • y ∈ cell) :
    ‖(δ^α * periodicGreen α (δ • z) - plane α z) -
       (δ^α * periodicGreen α (δ • y) - plane α y)‖ ≤
      δ^(α+1) * ‖z-y‖ * ∑' j, imageWeight α j := by
  have hs (x : Point) : δ^α * plane α (δ • x) = plane α x := by
    simp only [plane,G,GraphKernel.potential,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [mul_pow,mul_pow,← mul_add,mul_rpow (sq_nonneg _) (by positivity),
      ← rpow_natCast_mul hd.le,show (↑(2:ℕ):ℝ) * (-α/2) = -α by norm_num; ring,
      rpow_neg hd.le]
    have hp := rpow_pos_of_pos hd α
    field_simp
  have he (x : Point) : δ^α * periodicGreen α (δ • x) - plane α x =
      δ^α * (periodicGreen α (δ • x) - plane α (δ • x)) := by rw [mul_sub,hs]
  rw [he,he,← mul_sub,norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos hd α).le]
  apply le_trans (mul_le_mul_of_nonneg_left (correction_lipschitz ha hb hz hy)
    (rpow_pos_of_pos hd _).le)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hd.le,rpow_add_one hd.ne']
  exact le_of_eq (by ring)

end GsqgSingular.Riesz
