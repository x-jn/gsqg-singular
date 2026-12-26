/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRow

@[expose] public section

/-!
# The zero angular mode of paired vertical sources

At horizontal mode zero, periodization of the unsubtracted potential
would diverge. Pairing two vertical points before summing gives a
uniformly summable estimate on every noncentral row.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α s t : ℝ}

private theorem unit_zero (ha : 1 < α) (hb : α < 2) (hs : |s| ≤ 1) (hn : s ≠ 0) :
    IntegrableOn (fun x => periodicGreen α (x,s)) (segment (2*π)) ∧
    (∫ x in segment (2*π), periodicGreen α (x,s)) =
      Band.base (α-1) |s| + (unitModeJet α 0 0 s).re := by
  have hv : |1*s| < π := by rw [one_mul]; linarith [two_le_pi]
  have hi := periodicMode_integrable ha hb zero_lt_one (one_mul (2*π)) 0 hv hn
  have he := periodicMode_eq ha hb zero_lt_one (one_mul (2*π)) 0 hv hn
  constructor
  · simpa [periodicIntegrand,wave,segment] using hi.re
  · simpa [periodicMode,periodicIntegrand,wave,segment,modeError,modeErrorJet,Band.G,
      hn,integral_complex_ofReal] using congrArg Complex.re he

def zeroPiece (α s t : ℝ) (j : Mode) (x : ℝ) :=
  imagePair α (x,s) (x,t) j.swap

private theorem zeroPiece_eq (α s t : ℝ) (j : Mode) (x : ℝ) :
    zeroPiece α s t j x =
      G α (x+(j.2:ℝ)*(2*π)) (s+(j.1:ℝ)*(2*π)) -
      G α (x+(j.2:ℝ)*(2*π)) (t+(j.1:ℝ)*(2*π)) := by
  simp only [zeroPiece,imagePair,plane,lattice,Prod.fst_swap,Prod.snd_swap,
    Prod.fst_add,Prod.snd_add,mul_comm (2*π)]

private theorem shift_integrable (ha : 1 < α) (hb : α < 2) (hs : |s| ≤ 1)
    (hn : s ≠ 0) (j : Mode) :
    IntegrableOn (fun x => G α (x+(j.2:ℝ)*(2*π)) (s+(j.1:ℝ)*(2*π))) (segment (2*π)) :=
  ((section_integrable ha hb (off_row two_pi_pos (by linarith [two_le_pi]) hn j.1)).comp_add_right
    ((j.2:ℝ)*(2*π))).integrableOn

private theorem zeroPiece_integrable (ha : 1 < α) (hb : α < 2)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hn : s ≠ 0) (hn' : t ≠ 0) (j : Mode) :
    IntegrableOn (zeroPiece α s t j) (segment (2*π)) := by
  rw [funext (zeroPiece_eq α s t j)]
  exact (shift_integrable ha hb hs hn j).sub (shift_integrable ha hb ht hn' j)

def zeroTerm (q s t : ℝ) (a : ℤ) :=
  Band.base q |s+(a:ℝ)*(2*π)| - Band.base q |t+(a:ℝ)*(2*π)|

private theorem zeroPiece_row (ha : 1 < α) (hb : α < 2)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hn : s ≠ 0) (hn' : t ≠ 0) (a : ℤ) :
    HasSum (fun b : ℤ => ∫ x in segment (2*π), zeroPiece α s t (a,b) x)
      (zeroTerm (α-1) s t a) := by
  have h₁ := off_row two_pi_pos (by linarith [two_le_pi]) hn a
  have h₂ := off_row two_pi_pos (by linarith [two_le_pi]) hn' a
  have h := (line_tile_sum two_pi_pos (section_integrable ha hb h₁)).sub
    (line_tile_sum two_pi_pos (section_integrable ha hb h₂))
  rw [horizontal_zero ha hb h₁,horizontal_zero ha hb h₂,
    ← Band.base_eq (abs_pos.mpr h₁),← Band.base_eq (abs_pos.mpr h₂)] at h
  refine h.congr_fun fun b => ?_
  simp only [zeroPiece_eq,integral_sub (shift_integrable ha hb hs hn (a,b))
    (shift_integrable ha hb ht hn' (a,b))]

private theorem unit_box {x : ℝ} (hx : x ∈ segment (2*π)) (hs : |s| ≤ 1) : (x,s) ∈ cell := by
  have h : |x| ≤ π := by simpa using (abs_le.mpr hx : |x| ≤ 2*π/2)
  have h' : |s| ≤ π := by linarith [two_le_pi]
  exact ⟨⟨(abs_le.mp h).1,(abs_le.mp h').1⟩,⟨(abs_le.mp h).2,(abs_le.mp h').2⟩⟩

def zeroWeight (α : ℝ) (j : Mode) :=
  volume.real (segment (2*π)) * (2 * imageWeight α j.swap)

theorem zeroWeight_summable (ha : 1 < α) : Summable (zeroWeight α) := by
  have hs : Summable (fun j : Mode => imageWeight α j.swap) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr (imageWeight_summable ha)
  exact (hs.mul_left 2).mul_left _

theorem zeroWeight_nonneg (ha : 1 < α) (hb : α < 2) (j : Mode) :
    0 ≤ zeroWeight α j :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (imageWeight_nonneg ha hb _))

private theorem zeroPiece_bound (ha : 1 < α) (hb : α < 2)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hn : s ≠ 0) (hn' : t ≠ 0)
    {j : Mode} (hj : j ≠ 0) :
    (∫ x in segment (2*π), ‖zeroPiece α s t j x‖) ≤ zeroWeight α j := by
  have hi := (zeroPiece_integrable ha hb hs ht hn hn' j).norm
  have hj' : j.swap ≠ 0 := by
    intro he
    exact hj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  apply le_trans (integral_mono_ae hi (integrableOn_const (C:=2*imageWeight α j.swap)) ?_)
  · rw [setIntegral_const,smul_eq_mul,zeroWeight]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hd : ‖(x,s) - (x,t)‖ ≤ 2 := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs]
    exact max_le (by norm_num) ((abs_sub _ _).trans (by linarith))
  exact (image_diff_le ha hb (unit_box hx hs) (unit_box hx ht) hj').trans
    (mul_le_mul_of_nonneg_right hd (imageWeight_nonneg ha hb _))

def zeroRowWeight (α : ℝ) (a : ℤ) := ∑' b : ℤ, zeroWeight α (a,b)

theorem zeroRowWeight_summable (ha : 1 < α) : Summable (zeroRowWeight α) :=
  (zeroWeight_summable ha).prod

theorem zeroRowWeight_nonneg (ha : 1 < α) (hb : α < 2) (a : ℤ) : 0 ≤ zeroRowWeight α a :=
  tsum_nonneg fun _ => zeroWeight_nonneg ha hb _

theorem zeroTerm_bound (ha : 1 < α) (hb : α < 2)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hn : s ≠ 0) (hn' : t ≠ 0)
    {a : ℤ} (h : a ≠ 0) : ‖zeroTerm (α-1) s t a‖ ≤ zeroRowWeight α a := by
  have hw := (zeroWeight_summable ha).prod_factor a
  have hi := zeroPiece_row ha hb hs ht hn hn' a
  have H (b : ℤ) : ‖∫ x in segment (2*π), zeroPiece α s t (a,b) x‖ ≤ zeroWeight α (a,b) :=
    (norm_integral_le_integral_norm _).trans
      (zeroPiece_bound ha hb hs ht hn hn' (by intro he; exact h (congrArg Prod.fst he)))
  rw [← hi.tsum_eq]
  exact (norm_tsum_le_tsum_norm (hw.of_norm_bounded H).norm).trans
    ((hw.of_norm_bounded H).norm.tsum_le_tsum H hw)

theorem zeroTerm_sum (ha : 1 < α) (hb : α < 2)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hn : s ≠ 0) (hn' : t ≠ 0) :
    HasSum (fun a : ℤ => if a = 0 then 0 else zeroTerm (α-1) s t a)
      ((unitModeJet α 0 0 s).re - (unitModeJet α 0 0 t).re) := by
  let A := fun j => ∫ x in segment (2*π), ‖zeroPiece α s t j x‖
  have hsum : Summable A := by
    have h₀ : Summable (fun j : Mode => if j = 0 then A 0 else 0) := (hasSum_ite_eq _ _).summable
    refine (h₀.add (zeroWeight_summable ha)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl]
      exact le_add_of_nonneg_right (zeroWeight_nonneg ha hb _)
    rw [ite_eq_right hj,zero_add]
    exact zeroPiece_bound ha hb hs ht hn hn' hj
  have he : (∫ x in segment (2*π), ∑' j, zeroPiece α s t j x) =
      (Band.base (α-1) |s| + (unitModeJet α 0 0 s).re) -
      (Band.base (α-1) |t| + (unitModeJet α 0 0 t).re) := by
    obtain ⟨hi,hi'⟩ := unit_zero ha hb hs hn
    obtain ⟨hj,hj'⟩ := unit_zero ha hb ht hn'
    rw [← hi',← hj',← integral_sub hi hj]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have hz := unit_box hx hs
    have hy := unit_box hx ht
    have h := imagePair_sum_of (otherImages_summable ha hb hz hy)
    rw [← periodicGreen_diff ha hb hz hy] at h
    exact ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr h).tsum_eq
  have hu := (hasSum_integral_of_summable_integral_norm
    (zeroPiece_integrable ha hb hs ht hn hn') hsum).prod_fiberwise
      (zeroPiece_row ha hb hs ht hn hn')
  rw [he] at hu
  have h := hu.sub (hasSum_ite_eq (0:ℤ) (Band.base (α-1) |s| - Band.base (α-1) |t|))
  rw [show (Band.base (α-1) |s| + (unitModeJet α 0 0 s).re) -
      (Band.base (α-1) |t| + (unitModeJet α 0 0 t).re) -
        (Band.base (α-1) |s| - Band.base (α-1) |t|) =
      (unitModeJet α 0 0 s).re - (unitModeJet α 0 0 t).re by ring] at h
  refine h.congr_fun fun a => ?_
  by_cases hj : a = 0 <;> simp [zeroTerm,hj]

theorem zeroMode_even (ha : 1 < α) (hb : α < 2) (hs : |s| ≤ 1) :
    (unitModeJet α 0 0 (-s)).re = (unitModeJet α 0 0 s).re := by
  by_cases hn : s = 0
  · rw [hn,neg_zero]
  have hu := zeroTerm_sum ha hb hs (by rwa [abs_neg]) hn (neg_ne_zero.mpr hn)
  have he : HasSum (fun a : ℤ => if a = 0 then 0 else zeroTerm (α-1) s (-s) a)
      (-((unitModeJet α 0 0 s).re - (unitModeJet α 0 0 (-s)).re)) := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hu.neg).congr_fun fun a => ?_
    simp only [Function.comp_apply,Equiv.neg_apply,neg_eq_zero,zeroTerm,
      Int.cast_neg,neg_mul,← neg_add,abs_neg]
    by_cases hj : a = 0
    · simp [hj]
    rw [ite_eq_right hj,ite_eq_right hj,neg_sub,show s + -((a:ℝ)*(2*π)) = -(-s+a*(2*π)) by ring,abs_neg]
  linarith only [hu.unique he]

end GsqgSingular.Riesz
