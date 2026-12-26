/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMonomial
public import GsqgSingular.RieszJet

@[expose] public section

/-!
# Mixed derivatives of the periodic correction

For horizontal derivatives at the period endpoints the representation
on the closed cell alone would not suffice. We use an enlarged open
square, strictly separated from every noncentral image.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α x y : ℝ} {j : Mode} {w : List Axis}

def margin : Set ℝ := Ioo (-(5*π/4)) (5*π/4)

theorem margin_open : IsOpen margin := isOpen_Ioo

theorem margin_cell {x : ℝ} (hx : |x| ≤ π) : x ∈ margin :=
  abs_lt.mp (hx.trans_lt (by linarith [pi_pos]))

private theorem axis_far (hx : x ∈ margin) (m : ℤ) :
    (3/2:ℝ) * |(m:ℝ)| ≤ |x+2*π*m| := by
  by_cases hm : m = 0
  · simp [hm]
  have hi : (1:ℝ) ≤ |(m:ℝ)| := by
    have ht : (1:ℤ) ≤ |m| := abs_pos.mpr hm
    exact_mod_cast ht
  have he : |2*π*(m:ℝ)| ≤ |x+2*π*m| + |x| := by
    simpa using abs_sub (x+2*π*(m:ℝ)) x
  rw [abs_mul,abs_of_pos two_pi_pos] at he
  have hx' : |x| < 5*π/4 := abs_lt.mpr hx
  linarith only [he,hx',mul_le_mul_of_nonneg_right two_le_pi (abs_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hi pi_pos.le]

private theorem squared_margin (hx : x ∈ margin) (hy : y ∈ margin) (hj : j ≠ 0) :
    1+freq j^2 ≤ PV.radius (x+(lattice j).1,y+(lattice j).2)^2 := by
  have h₁ := pow_le_pow_left₀ (by positivity) (axis_far hx j.1) 2
  have h₂ := pow_le_pow_left₀ (by positivity) (axis_far hy j.2) 2
  simp only [mul_pow,sq_abs] at h₁ h₂
  rw [GraphKernel.radius_sq]
  change 1 + freq j ^ 2 ≤ (x + 2*π*j.1)^2 + (y + 2*π*j.2)^2
  nlinarith only [h₁,h₂,one_le_freq hj,freq_sq j]

private theorem noncentral (hx : x ∈ margin) (hy : y ∈ margin) (hj : j ≠ 0) :
    (x+(lattice j).1,y+(lattice j).2) ≠ (0,0) := by
  intro he
  have h := squared_margin hx hy hj
  rw [he,GraphKernel.radius_sq] at h
  nlinarith [sq_nonneg (freq j)]

def imageTerm (α : ℝ) (w : List Axis) (j : Mode) (x y : ℝ) :=
  if j = 0 then 0 else
    planeJet α w (x+(lattice j).1) (y+(lattice j).2) -
      (if w = [] then plane α (lattice j) else 0)

private theorem term_nil (α x y : ℝ) (j : Mode) :
    imageTerm α [] j x y = otherImages α (x,y) 0 j := by
  simp [imageTerm,otherImages,imagePair,plane]

private theorem term_deriv (α : ℝ) (w : List Axis) (j : Mode)
    (hx : x ∈ margin) (hy : y ∈ margin) :
    HasDerivAt (fun t => imageTerm α w j t y) (imageTerm α (w ++ [Axis.h]) j x y) x ∧
    HasDerivAt (fun t => imageTerm α w j x t) (imageTerm α (w ++ [Axis.v]) j x y) y := by
  by_cases hj : j = 0
  · simp only [imageTerm,ite_eq_left hj]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  obtain ⟨hu,hv⟩ := planeJet_deriv α w (noncentral hx hy hj)
  have hu' := (hu.comp x ((hasDerivAt_id' x).add_const (lattice j).1)).sub_const
    (if w = [] then plane α (lattice j) else 0)
  have hv' := (hv.comp y ((hasDerivAt_id' y).add_const (lattice j).2)).sub_const
    (if w = [] then plane α (lattice j) else 0)
  simp only [imageTerm,ite_eq_right hj,List.append_eq_nil_iff,List.cons_ne_nil,and_false,
    ite_false,sub_zero,Function.comp_apply,mul_one] at hu' hv' ⊢
  exact ⟨hu',hv'⟩

private theorem term_le (ha : 1 < α) (hb : α < 2)
    (hx : x ∈ margin) (hy : y ∈ margin) (hw : w ≠ []) (j : Mode) :
    ‖imageTerm α w j x y‖ ≤ (3^w.length * w.length.factorial:ℝ) * imageWeight α j := by
  by_cases hj : j = 0
  · rw [imageTerm,ite_eq_left hj,norm_zero]
    exact mul_nonneg (by positivity) (imageWeight_nonneg ha hb _)
  rw [imageTerm,ite_eq_right hj,ite_eq_right hw,sub_zero,Real.norm_eq_abs]
  have hc := GraphKernel.greenConstant_pos ha hb
  have hr := squared_margin hx hy hj
  have hR := GraphKernel.radius_pos (noncentral hx hy hj)
  let R := PV.radius (x+(lattice j).1,y+(lattice j).2)
  have h₁ : 1 ≤ R := by unfold R; nlinarith [sq_nonneg (freq j)]
  have hn : (1:ℝ) ≤ w.length := by
    exact_mod_cast (show 1 ≤ w.length by cases w <;> simp_all)
  have hh : R ^ (-α-(w.length:ℝ)) ≤ (1+freq j^2) ^ (-((α+1)/2)) := by
    calc
      _ ≤ R ^ (-(α+1)) := rpow_le_rpow_of_exponent_le h₁ (by linarith)
      _ = (R ^ 2) ^ (-((α+1)/2)) := by
        rw [← rpow_natCast_mul hR.le,show (↑(2:ℕ):ℝ) * (-((α+1)/2)) = -(α+1) by norm_num; ring]
      _ ≤ _ := rpow_le_rpow_of_nonpos (by positivity) hr (by linarith)
  apply le_trans (planeJet_bound ha hb w (noncentral hx hy hj))
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold imageWeight
  convert mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 12*π by linarith [two_le_pi])
    (show 0 ≤ GraphKernel.greenConstant α * (3^w.length * w.length.factorial:ℝ) *
      (1+freq j^2) ^ (-((α+1)/2)) by positivity) using 1 <;> ring

private theorem term_summable (ha : 1 < α) (hb : α < 2)
    (hx : x ∈ margin) (hy : y ∈ margin) (w : List Axis) :
    Summable (fun j => imageTerm α w j x y) := by
  by_cases hw : w = []
  · subst w
    have h₀ := margin_cell (show |(0:ℝ)| ≤ π by simpa using pi_pos.le)
    have hs : Summable (fun j => imageTerm α [] j 0 0) := by
      simp [term_nil,otherImages,imagePair,show ((0,0):Point) = 0 by rfl]
    have hv : Summable (fun j => imageTerm α [] j 0 y) := by
      apply summable_of_summable_hasDerivAt_of_isPreconnected
        (g:=fun j t => imageTerm α [] j 0 t) (g':=fun j t => imageTerm α [Axis.v] j 0 t)
        ((imageWeight_summable ha).mul_left (3^([Axis.v].length)*[Axis.v].length.factorial:ℝ))
        margin_open (convex_Ioo _ _).isPreconnected _ _ h₀ hs hy
      · exact fun j t ht => (term_deriv α [] j h₀ ht).2
      · exact fun j t ht => term_le ha hb h₀ ht (show [Axis.v] ≠ [] by simp) j
    apply summable_of_summable_hasDerivAt_of_isPreconnected
      (g:=fun j t => imageTerm α [] j t y) (g':=fun j t => imageTerm α [Axis.h] j t y)
      ((imageWeight_summable ha).mul_left (3^([Axis.h].length)*[Axis.h].length.factorial:ℝ))
      margin_open (convex_Ioo _ _).isPreconnected _ _ h₀ hv hx
    · exact fun j t ht => (term_deriv α [] j ht hy).1
    · exact fun j t ht => term_le ha hb ht hy (show [Axis.h] ≠ [] by simp) j
  · exact ((imageWeight_summable ha).mul_left (3^w.length * w.length.factorial:ℝ)).of_norm_bounded
      (term_le ha hb hx hy hw)

/-- The constant is present only in order zero. -/
def correctionJet (α : ℝ) (w : List Axis) (x y : ℝ) :=
  (if w = [] then correction α 0 0 else 0) + ∑' j, imageTerm α w j x y

theorem correctionJet_nil (ha : 1 < α) (hb : α < 2) (hx : x ∈ margin) (hy : y ∈ margin) :
    correctionJet α [] x y = correction α x y := by
  have hs : Summable (otherImages α (x,y) 0) := by
    simpa only [term_nil] using term_summable ha hb hx hy []
  have he : periodicGreen α (x,y) - periodicGreen α 0 =
      plane α (x,y)-plane α 0 + ∑' j, otherImages α (x,y) 0 j :=
    ((periodicGreen_images ha hb (x,y)).of_norm.hasSum.sub
      (periodicGreen_images ha hb 0).of_norm.hasSum).unique (balanced_diff_sum_of ha hb hs)
  simp only [correctionJet,ite_true,term_nil]
  change (periodicGreen α 0 - plane α 0) + ∑' j, otherImages α (x,y) 0 j =
    periodicGreen α (x,y) - plane α (x,y)
  linarith only [he]

set_option maxHeartbeats 500000 in
theorem correctionJet_deriv (ha : 1 < α) (hb : α < 2)
    (hx : x ∈ margin) (hy : y ∈ margin) (w : List Axis) :
    HasDerivAt (fun t => correctionJet α w t y) (correctionJet α (w++[Axis.h]) x y) x ∧
    HasDerivAt (fun t => correctionJet α w x t) (correctionJet α (w++[Axis.v]) x y) y := by
  have hs := term_summable ha hb hx hy w
  have hh : w ++ [Axis.h] ≠ [] := by simp
  have hv : w ++ [Axis.v] ≠ [] := by simp
  simp only [correctionJet,ite_eq_right hh,ite_eq_right hv,zero_add]
  constructor
  · apply HasDerivAt.const_add
    exact hasDerivAt_tsum_of_isPreconnected
      (g:=fun j t => imageTerm α w j t y) (g':=fun j t => imageTerm α (w++[Axis.h]) j t y)
      ((imageWeight_summable ha).mul_left
        (3^((w++[Axis.h]).length) * (w++[Axis.h]).length.factorial:ℝ))
      margin_open (convex_Ioo _ _).isPreconnected
      (fun j t ht => (term_deriv α w j ht hy).1) (fun j t ht => term_le ha hb ht hy hh j)
      hx hs hx
  · apply HasDerivAt.const_add
    exact hasDerivAt_tsum_of_isPreconnected
      (g:=fun j t => imageTerm α w j x t) (g':=fun j t => imageTerm α (w++[Axis.v]) j x t)
      ((imageWeight_summable ha).mul_left
        (3^((w++[Axis.v]).length) * (w++[Axis.v]).length.factorial:ℝ))
      margin_open (convex_Ioo _ _).isPreconnected
      (fun j t ht => (term_deriv α w j hx ht).2) (fun j t ht => term_le ha hb hx ht hv j)
      hy hs hy

theorem correctionJet_bound (ha : 1 < α) (hb : α < 2)
    (hx : |x| ≤ π) (hy : |y| < π) (w : List Axis) :
    |correctionJet α w x y| ≤ correctionConstant α * 3^w.length * w.length.factorial := by
  have hm := margin_cell hx
  have hn := margin_cell hy.le
  by_cases hw : w = []
  · subst w
    rw [correctionJet_nil ha hb hm hn]
    simpa using correction_bound ha hb hx hy 0
  have hs := (term_summable ha hb hm hn w).norm
  rw [correctionJet,ite_eq_right hw,zero_add,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (term_le ha hb hm hn hw)
    ((imageWeight_summable ha).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  have hc : (∑' j, imageWeight α j) ≤ correctionConstant α := by
    have hp : 0 ≤ ∑' j, imageWeight α j := tsum_nonneg (imageWeight_nonneg ha hb)
    unfold correctionConstant
    linarith only [mul_nonneg pi_pos.le hp,abs_nonneg (correction α 0 0)]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

/-- An open neighborhood is needed to infer joint Fréchet smoothness at the seams. -/
theorem correctionJet_margin (ha : 1 < α) (hb : α < 2)
    (hx : x ∈ margin) (hy : y ∈ margin) (hw : w ≠ []) :
    ‖correctionJet α w x y‖ ≤
      (3^w.length * w.length.factorial:ℝ) * ∑' j, imageWeight α j := by
  have hs := (term_summable ha hb hx hy w).norm
  rw [correctionJet,ite_eq_right hw,zero_add]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (term_le ha hb hx hy hw)
    ((imageWeight_summable ha).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left]

end GsqgSingular.Riesz
