/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPeriod
public import GsqgSingular.RieszMode

@[expose] public section

/-!
# Fourier integrals of paired lattice rows

For fixed vertical displacement, subtract the value at horizontal
coordinate zero before integrating. This gives an absolutely summable
two-dimensional series. Every subtracted constant has exactly zero
Fourier coefficient at a nonzero angular mode.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α δ L v x : ℝ} {m : ℤ}

theorem off_row (hL : 0 < L) (hv : |v| ≤ L/2) (hne : v ≠ 0) (j : ℤ) :
    v+(j:ℝ)*L ≠ 0 := by
  by_cases hj : j = 0
  · simpa [hj] using hne
  have hi : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| from abs_pos.mpr hj)
  intro he
  have hh := congrArg abs (eq_neg_of_add_eq_zero_right he)
  rw [abs_mul,abs_of_pos hL,abs_neg] at hh
  linarith [mul_le_mul_of_nonneg_right hi hL.le]

theorem line_wave_integrable (L k : ℝ) : IntegrableOn (wave k) (segment L) :=
  (show Continuous (wave k) by unfold wave; fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem line_wave_zero (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π) (hm : m ≠ 0) :
    (∫ x in segment L, wave (δ*m) x) = 0 := by
  have hc : -Complex.I * ((δ*m:ℝ):ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr hm)))
  have he := wave_period hper m 1 (-(L/2))
  rw [Int.cast_one,one_mul,show -(L/2)+L = L/2 by ring] at he
  unfold wave at he
  unfold segment wave
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    integral_exp_mul_complex hc,he,sub_self,zero_div]

/-- The vertical image number comes first so that rows can be summed
over the horizontal number. -/
def rowPiece (α δ k v : ℝ) (j : Mode) (x : ℝ) : ℂ :=
  wave k x * ((δ^α * imagePair α (δ*x,δ*v) (0,δ*v) j.swap : ℝ):ℂ)

private theorem shifted_G (α : ℝ) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (j : Mode) (x v : ℝ) :
    δ^α * plane α ((δ*x,δ*v) + lattice j.swap) =
      G α (x+(j.2:ℝ)*L) (v+(j.1:ℝ)*L) := by
  rw [← scale_plane α hδ (x+(j.2:ℝ)*L) (v+(j.1:ℝ)*L)]
  simp only [plane,lattice,Prod.fst_add,Prod.snd_add,Prod.fst_swap,Prod.snd_swap]
  rw [show δ*(x+(j.2:ℝ)*L) = δ*x + 2*π*j.2 by rw [← hper]; ring,
      show δ*(v+(j.1:ℝ)*L) = δ*v + 2*π*j.1 by rw [← hper]; ring]

theorem rowPiece_eq (α : ℝ) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (m : ℤ) (v : ℝ) (j : Mode) :
    rowPiece α δ (δ*m) v j =
      fun x => wave (δ*m) (x+(j.2:ℝ)*L) * (G α (x+(j.2:ℝ)*L) (v+(j.1:ℝ)*L):ℂ) -
        wave (δ*m) x * (G α ((j.2:ℝ)*L) (v+(j.1:ℝ)*L):ℂ) := by
  have he := shifted_G α hδ hper j 0 v
  rw [mul_zero,zero_add] at he
  funext x
  rw [rowPiece,imagePair,mul_sub,he,shifted_G α hδ hper,wave_period hper,Complex.ofReal_sub,mul_sub]

theorem rowPiece_integrable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (m : ℤ) (hv : |v| ≤ L/2) (hne : v ≠ 0) (j : Mode) :
    IntegrableOn (rowPiece α δ (δ*m) v j) (segment L) := by
  rw [rowPiece_eq α hδ hper]
  exact ((horizontal_integrable ha hb _ (off_row hL hv hne j.1)).comp_add_right
    ((j.2:ℝ)*L)).integrableOn.sub ((line_wave_integrable _ _).mul_const _)

theorem rowPiece_transform (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |v| ≤ L/2) (hne : v ≠ 0) (a : ℤ) :
    HasSum (fun b : ℤ => ∫ x in segment L, rowPiece α δ (δ*m) v (a,b) x)
      (block (α-1) (δ*m) (v+(a:ℝ)*L):ℂ) := by
  have hi := horizontal_integrable ha hb (δ*m) (off_row hL hv hne a)
  have ht := line_tile_sum hL hi
  rw [horizontal ha hb _ (off_row hL hv hne a)] at ht
  refine ht.congr_fun fun b => ?_
  rw [rowPiece_eq α hδ hper,integral_sub (hi.comp_add_right ((b:ℝ)*L)).integrableOn
    ((line_wave_integrable L (δ*m)).mul_const _),integral_mul_const,
    line_wave_zero hδ hL hper hm,zero_mul,sub_zero]

private theorem in_box (hx : |x| ≤ π) (hv : |v| ≤ π) : (x,v) ∈ cell :=
  ⟨⟨(abs_le.mp hx).1,(abs_le.mp hv).1⟩,⟨(abs_le.mp hx).2,(abs_le.mp hv).2⟩⟩

theorem rowPiece_sum (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (k : ℝ) (hv : |v| ≤ L/2) (hx : x ∈ segment L) :
    HasSum (fun j => rowPiece α δ k v j x)
      (periodicIntegrand α δ k v x - wave k x * ((δ^α*periodicGreen α (0,δ*v):ℝ):ℂ)) := by
  have hz := in_box (hregion hδ hper (abs_le.mpr hx)) (hregion hδ hper hv)
  have hy := in_box (show |(0:ℝ)| ≤ π by simpa using pi_pos.le) (hregion hδ hper hv)
  have hs := imagePair_sum_of (otherImages_summable ha hb hz hy)
  rw [← periodicGreen_diff ha hb hz hy] at hs
  have ht := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hs
  rw [periodicIntegrand,← mul_sub,← Complex.ofReal_sub,← mul_sub]
  exact (Complex.hasSum_ofReal.mpr (ht.mul_left (δ^α))).mul_left (wave k x)

private theorem rowPiece_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (k : ℝ) (hv : |v| ≤ L/2) (hx : x ∈ segment L)
    {j : Mode} (hj : j ≠ 0) :
    ‖rowPiece α δ k v j x‖ ≤ δ^α * π * imageWeight α j.swap := by
  have hr := hregion hδ hper (abs_le.mpr hx)
  have hz := in_box hr (hregion hδ hper hv)
  have hy := in_box (show |(0:ℝ)| ≤ π by simpa using pi_pos.le) (hregion hδ hper hv)
  have hj' : j.swap ≠ 0 := by
    intro he
    exact hj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have hd : ‖(δ*x,δ*v) - (0,δ*v)‖ ≤ π := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,Real.norm_eq_abs]
    exact max_le hr pi_pos.le
  rw [rowPiece,norm_mul,wave_norm,one_mul,Complex.norm_real,norm_mul,
    Real.norm_of_nonneg (rpow_pos_of_pos hδ _).le,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((image_diff_le ha hb hz hy hj').trans
    (mul_le_mul_of_nonneg_right hd (imageWeight_nonneg ha hb _))) (by positivity)

theorem rowPiece_summable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hL : 0 < L) (hper : δ*L = 2*π) (m : ℤ) (hv : |v| ≤ L/2) (hne : v ≠ 0) :
    Summable (fun j => ∫ x in segment L, ‖rowPiece α δ (δ*m) v j x‖) := by
  let A := fun j => ∫ x in segment L, ‖rowPiece α δ (δ*m) v j x‖
  have hs : Summable (fun j : Mode => imageWeight α j.swap) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr (imageWeight_summable ha)
  have h₀ : Summable (fun j : Mode => if j = 0 then A 0 else 0) := (hasSum_ite_eq _ _).summable
  have H := h₀.add ((hs.mul_left (δ^α*π)).mul_left (volume.real (segment L)))
  have hA (j : Mode) : 0 ≤ A j := integral_nonneg fun _ => norm_nonneg _
  refine H.of_nonneg_of_le hA fun j => ?_
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl]
    have hg := imageWeight_nonneg ha hb (0:Mode).swap
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hj,zero_add]
  have hi := (rowPiece_integrable ha hb hδ hL hper m hv hne j).norm
  apply le_trans (integral_mono_ae hi
    (integrableOn_const (C:=δ^α*π*imageWeight α j.swap)) ?_)
  · rw [setIntegral_const,smul_eq_mul]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact rowPiece_bound ha hb hδ hper _ hv hx hj

end GsqgSingular.Riesz
