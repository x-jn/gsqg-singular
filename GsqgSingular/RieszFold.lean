/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRow

@[expose] public section

/-!
# Exact agreement of the two periodizations in (fs:periodic)

The horizontal coefficient of the actual two-dimensional kernel is
the sum of the one-dimensional translates of the frozen kernel.
No a.e. version of uniqueness of Fourier coefficients is needed.
The identity holds for every nonzero separation in the closed cell.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {α δ L v : ℝ} {m : ℤ}

theorem periodicMode_hasSum (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |v| ≤ L/2) (hne : v ≠ 0) :
    IntegrableOn (periodicIntegrand α δ (δ*m) v) (segment L) ∧
      HasSum (fun a : ℤ => (block (α-1) (δ*m) (v+(a:ℝ)*L):ℂ))
        (periodicMode α L δ (δ*m) v) := by
  let F := rowPiece α δ (δ*m) v
  let c := ((δ^α * periodicGreen α (0,δ*v):ℝ):ℂ)
  have hi : ∀ j, IntegrableOn (F j) (segment L) := rowPiece_integrable ha hb hδ hL hper m hv hne
  have hs := rowPiece_summable ha hb hδ hL hper m hv hne
  have ht := (series_control hi hs).2
  have hc := (line_wave_integrable L (δ*m)).mul_const c
  have he : periodicIntegrand α δ (δ*m) v =ᵐ[volume.restrict (segment L)]
      fun x => (∑' j, F j x) + wave (δ*m) x * c := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (sub_add_cancel _ _).symm.trans
      (congrArg (· + wave (δ*m) x * c) (rowPiece_sum ha hb hδ hper (δ*m) hv hx).tsum_eq.symm)
  refine ⟨(ht.add hc).congr he.symm,?_⟩
  have heq : periodicMode α L δ (δ*m) v = ∫ x in segment L, ∑' j, F j x := by
    change (∫ x in segment L, periodicIntegrand α δ (δ*m) v x) = _
    rw [integral_congr_ae he,integral_add ht hc,integral_mul_const,
      line_wave_zero hδ hL hper hm,zero_mul,add_zero]
  rw [heq]
  exact (hasSum_integral_of_summable_integral_norm hi hs).prod_fiberwise
    (rowPiece_transform ha hb hδ hL hper hm hv hne)

theorem periodicMode_eq_periodicBlock (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |v| ≤ L/2) (hne : v ≠ 0) :
    periodicMode α L δ (δ*m) v = (periodicBlock (α-1) L (δ*m) v:ℂ) := by
  rw [periodicBlock,periodFold,Complex.ofReal_tsum]
  exact (periodicMode_hasSum ha hb hδ hL hper hm hv hne).2.tsum_eq.symm

theorem periodicBlock_hasSum (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |v| ≤ L/2) (hne : v ≠ 0) :
    HasSum (fun a : ℤ => Band.G (α-1) |δ*m| |v+(a:ℝ)*L|)
      (periodicBlock (α-1) L (δ*m) v) := by
  have hs := (periodicMode_hasSum ha hb hδ hL hper hm hv hne).2
  rw [periodicMode_eq_periodicBlock ha hb hδ hL hper hm hv hne] at hs
  exact Complex.hasSum_ofReal.mp hs

/-- Image error at a nonzero integer mode and a nonsingular point. -/
theorem modeError_hasSum (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |v| < L/2) (hne : v ≠ 0) :
    HasSum (fun a : ℤ => if a = 0 then 0 else (block (α-1) (δ*m) (v+(a:ℝ)*L):ℂ))
      (modeError α δ (δ*m) v) := by
  have hs := (periodicMode_hasSum ha hb hδ hL hper hm hv.le hne).2
  have hy : |δ*v| < π := by
    rw [abs_mul,abs_of_pos hδ]
    linarith only [hper,mul_lt_mul_of_pos_left hv hδ]
  rw [periodicMode_eq ha hb hδ hper _ hy hne] at hs
  have ht := hs.sub (hasSum_ite_eq (0:ℤ) (Band.G (α-1) |δ*m| |v|:ℂ))
  rw [add_sub_cancel_left] at ht
  refine ht.congr_fun fun a => ?_
  by_cases hj : a = 0 <;> simp [hj,block]

end GsqgSingular.Riesz
