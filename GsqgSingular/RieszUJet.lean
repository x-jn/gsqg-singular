/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszZeroRow
public import GsqgSingular.RieszGError

@[expose] public section

/-!
# Two extra powers at horizontal frequency zero

Oddness of the source cancels the constant value of the smooth image
kernel. Evenness of the kernel cancels its first derivative at zero.
Every bound is uniform on the full interaction window.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α δ v s t : ℝ}

def angularRate (α δ : ℝ) (j : ℕ) (v : ℝ) :=
  (α-1+j) * angularJet α 0 δ j v + v * angularJet α 0 δ (j+1) v

theorem angularRate_vertical (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (j : ℕ) (hv : |δ*v| ≤ 1) :
    HasDerivAt (angularRate α δ j) (angularRate α δ (j+1) v) v := by
  have h₁ := angularJet_vertical ha hb hδ 0 j hv
  have h₂ := angularJet_vertical ha hb hδ 0 (j+1) hv
  convert! (h₁.const_mul (α-1+j)).add ((hasDerivAt_id' v).mul h₂) using 1
  simp only [angularRate,Nat.cast_add,Nat.cast_one]
  ring

theorem angularJet_zero_first (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) :
    angularJet α 0 δ 1 0 = 0 := by
  have hd := angularJet_vertical ha hb hδ 0 0 (v:=0) (by simp)
  have he : angularJet α 0 δ 0 =ᶠ[𝓝 0] fun x => angularJet α 0 δ 0 (-x) := by
    have hc : ContinuousAt (fun x => |δ*x|) 0 := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (show |δ*0| < 1 by simp))] with x hx
    rw [angularJet,angularJet,Int.cast_zero,mul_neg,zeroMode_even ha hb (le_of_lt hx)]
  have hd' := hd.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hu := hd.unique (hd'.congr_of_eventuallyEq he)
  simp only [mul_neg,mul_one] at hu
  linarith only [hu]

private theorem window (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (hv : |v| ≤ 5) : |δ*v| ≤ 1 := by
  rw [abs_mul,abs_of_pos hδ]
  linarith [mul_le_mul_of_nonneg_left hv hδ.le]

def Cjet (α : ℝ) (j : ℕ) := modeConstant α * 3^j * j.factorial

private theorem Cjet_pos (ha : 1 < α) (hb : α < 2) (j : ℕ) : 0 < Cjet α j := by
  have hc := modeConstant_pos ha hb
  unfold Cjet
  positivity

private theorem norm_high (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hδ' : δ ≤ 1/5)
    {j : ℕ} (hj : 2 ≤ j) (hv : |v| ≤ 5) :
    ‖angularJet α 0 δ j v‖ ≤ Cjet α j * δ^(α+1) := by
  have hx := window hδ hδ' hv
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  rw [angularJet,norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos hδ _).le,
    Real.norm_eq_abs,mul_comm]
  refine mul_le_mul ((Complex.abs_re_le_norm _).trans
    (unitModeJet_bound ha hb _ (v:=δ*v) (by linarith [two_le_pi]) _)) ?_
    (by positivity) (Cjet_pos ha hb _).le
  exact rpow_le_rpow_of_exponent_ge hδ (by linarith) (by linarith)

def Cpos (α : ℝ) (j : ℕ) := 5*Cjet α 2 + Cjet α j

private theorem Cpos_pos (ha : 1 < α) (hb : α < 2) (j : ℕ) : 0 < Cpos α j :=
  add_pos (mul_pos (by norm_num) (Cjet_pos ha hb _)) (Cjet_pos ha hb _)

private theorem norm_positive (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/5) {j : ℕ} (hj : 0 < j) (hv : |v| ≤ 5) :
    ‖angularJet α 0 δ j v‖ ≤ Cpos α j * δ^(α+1) := by
  by_cases hh : 2 ≤ j
  · exact (norm_high ha hb hδ hδ' hh hv).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (Cjet_pos ha hb 2).le)) (by positivity))
  have hj' : j = 1 := by omega
  subst j
  have ht := (convex_Icc (-5:ℝ) 5).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=angularJet α 0 δ 1) (f':=angularJet α 0 δ 2)
    (fun x hx => (angularJet_vertical ha hb hδ 0 1
      (window hδ hδ' (abs_le.mpr hx))).hasDerivWithinAt)
    (fun x hx => norm_high ha hb hδ hδ' le_rfl (abs_le.mpr hx))
    (show (0:ℝ) ∈ Icc (-5:ℝ) 5 by norm_num) (abs_le.mp hv)
  rw [angularJet_zero_first ha hb hδ,sub_zero,sub_zero,Real.norm_eq_abs] at ht
  have hp := Cjet_pos ha hb 2
  exact ht.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (by rw [Cpos,add_mul]; linarith only [mul_nonneg (Cjet_pos ha hb 1).le (rpow_pos_of_pos hδ (α+1)).le]))

/-- Switch from the error to its logarithmic dilation derivative. -/
def zeroKernel (α : ℝ) (b : Bool) (δ : ℝ) :=
  if b then angularRate α δ else angularJet α 0 δ

theorem zeroKernel_deriv (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ) (hv : |v| ≤ 5) :
    HasDerivAt (zeroKernel α b δ j) (zeroKernel α b δ (j+1) v) v := by
  cases b
  · exact angularJet_vertical ha hb hδ 0 j (window hδ hδ' hv)
  · exact angularRate_vertical ha hb hδ j (window hδ hδ' hv)

theorem zeroKernel_parameter (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/5) (j : ℕ) (hv : |v| ≤ 5) :
    HasDerivAt (fun d => zeroKernel α false d j v) (zeroKernel α true δ j v / δ) δ :=
  angularJet_parameter ha hb hδ 0 j (window hδ hδ' hv)

def Cboth (α : ℝ) (j : ℕ) := (α+j)*Cpos α j + 5*Cpos α (j+1)

theorem Cboth_pos (ha : 1 < α) (hb : α < 2) (j : ℕ) : 0 < Cboth α j :=
  add_pos (mul_pos (add_pos_of_pos_of_nonneg (zero_lt_one.trans ha) (Nat.cast_nonneg _))
    (Cpos_pos ha hb _)) (mul_pos (by norm_num) (Cpos_pos ha hb _))

private theorem zeroKernel_positive (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/5) (b : Bool) {j : ℕ} (hj : 0 < j) (hv : |v| ≤ 5) :
    ‖zeroKernel α b δ j v‖ ≤ Cboth α j * δ^(α+1) := by
  have hx := norm_positive ha hb hδ hδ' hj hv
  have h₁ := Cpos_pos ha hb j
  have h₂ := Cpos_pos ha hb (j+1)
  have hp : 0 ≤ α-1+j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  cases b
  · exact hx.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left h₁.le (by linarith : 1 ≤ α+j)).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ 5*Cpos α (j+1)))) (by positivity))
  change ‖angularRate α δ j v‖ ≤ _
  unfold angularRate
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx hp)
    (mul_le_mul hv (norm_positive ha hb hδ hδ' (Nat.succ_pos j) hv) (norm_nonneg _) (by norm_num))).trans
  unfold Cboth
  linarith only [mul_nonneg h₁.le (rpow_pos_of_pos hδ (α+1)).le]

theorem zeroKernel_diff (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ) (hs : |s| ≤ 5) (ht : |t| ≤ 5) :
    ‖zeroKernel α b δ j s - zeroKernel α b δ j t‖ ≤
      10*Cboth α (j+1)*δ^(α+1) := by
  have he := (convex_Icc (-5:ℝ) 5).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=zeroKernel α b δ j) (f':=zeroKernel α b δ (j+1))
    (fun x hx => (zeroKernel_deriv ha hb hδ hδ' b j (abs_le.mpr hx)).hasDerivWithinAt)
    (fun x hx => zeroKernel_positive ha hb hδ hδ' b (Nat.succ_pos j) (abs_le.mpr hx))
    (abs_le.mp ht) (abs_le.mp hs)
  have hx : ‖s-t‖ ≤ 10 := by rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  have hp := Cboth_pos ha hb (j+1)
  exact he.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))

end GsqgSingular.Riesz
