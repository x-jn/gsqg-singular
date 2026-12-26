/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMixedJet
public import GsqgSingular.RieszCutoff

@[expose] public section

/-!
# Horizontal differentiation of the cutoff error

The cutoff vanishes identically on an open strip around the vertical
axis. Only its horizontal derivatives of orders at most i enter the
constant for the i-th horizontal derivative. No growth condition in i
is imposed.
-/

noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α x y : ℝ} {χ : ℝ → ℝ}

/-- The cutoff factor missing from the plane term, at unit scale. -/
def missing (ρ : ℝ → ℝ) (x : ℝ) : ℝ := 1 - ρ (4*x/π)

def Vanishing (χ : ℝ → ℝ) : Prop := ∀ x, |x| < 1/4 → χ x = 0

theorem missing_vanishes {ρ : ℝ → ℝ} (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) :
    Vanishing (missing ρ) := by
  intro x hx
  apply sub_eq_zero.mpr
  apply Eq.symm
  apply hρ
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos pi_pos,div_le_iff₀ pi_pos]
  linarith [two_le_pi]

theorem Vanishing.deriv (h : Vanishing χ) : Vanishing (deriv χ) := by
  intro x hx
  have he : χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with t ht
    exact h t ht
  rw [he.deriv_eq,deriv_const]

def productJet (α : ℝ) : ℕ → (ℝ → ℝ) → List Axis → ℝ → ℝ → ℝ
  | 0, χ, w, x, y => χ x * planeJet α w x y
  | i+1, χ, w, x, y => productJet α i (deriv χ) w x y +
      productJet α i χ (w++[.h]) x y

private theorem product_vertical (α : ℝ) (hχ : Vanishing χ) (w : List Axis) (x y : ℝ) :
    HasDerivAt (fun t => productJet α 0 χ w x t) (productJet α 0 χ (w++[.v]) x y) y := by
  by_cases hx : x = 0
  · simp only [productJet,hχ x (by rw [hx]; norm_num),zero_mul]
    exact hasDerivAt_const _ _
  exact (planeJet_deriv α w (GraphKernel.off_axis hx y)).2.const_mul (χ x)

private theorem product_horizontal (α : ℝ) (hs : ContDiff ℝ ∞ χ) (hχ : Vanishing χ)
    (i : ℕ) (w : List Axis) (x y : ℝ) :
    HasDerivAt (fun t => productJet α i χ w t y) (productJet α (i+1) χ w x y) x := by
  induction i generalizing χ w with
  | zero =>
    by_cases hx : x = 0
    · have hx' : |x| < 1/4 := by rw [hx]; norm_num
      have he : (fun t => productJet α 0 χ w t y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx')] with t ht
        rw [productJet,hχ t ht,zero_mul]
      have hz : productJet α 1 χ w x y = 0 := by
        simp [productJet,hχ x hx',hχ.deriv x hx']
      rw [hz]
      exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he
    exact ((contDiff_infty_iff_deriv.mp hs).1 x).hasDerivAt.mul
      (planeJet_deriv α w (GraphKernel.off_axis hx y)).1
  | succ i ih =>
    exact (ih (contDiff_infty_iff_deriv.mp hs).2 hχ.deriv w).add (ih hs hχ (w++[.h]))

private def fac (n : ℕ) : ℝ := 12^n * n.factorial

private theorem fac_nonneg (n : ℕ) : 0 ≤ fac n := by unfold fac; positivity

private theorem fac_le (n : ℕ) : fac n ≤ fac (n+1) := by
  unfold fac
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)) (by positivity) (by positivity)

private theorem product_bound_zero (ha : 1 < α) (hb : α < 2) (hχ : Vanishing χ)
    {M : ℝ} (hM : 0 ≤ M) (hx : |χ x| ≤ M) (w : List Axis) (y : ℝ) :
    |productJet α 0 χ w x y| ≤ M * (16 * GraphKernel.greenConstant α) * fac w.length := by
  have hc := GraphKernel.greenConstant_pos ha hb
  by_cases he : |x| < 1/4
  · rw [productJet,hχ x he,zero_mul,abs_zero]
    exact mul_nonneg (by positivity) (fac_nonneg _)
  have hx' : x ≠ 0 := abs_pos.mp (by linarith)
  have hg := power_offset ha hb
    ((not_lt.mp he).trans (GraphKernel.abs_first_le_radius x y)) w.length
  have hp := planeJet_bound ha hb w (GraphKernel.off_axis hx' y)
  rw [productJet,abs_mul]
  refine (mul_le_mul hx (hp.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
    (abs_nonneg _) hM).trans_eq ?_
  rw [fac,show (12:ℝ)^w.length = 3^w.length * 4^w.length by rw [← mul_pow]; norm_num]
  ring

private theorem product_bound (ha : 1 < α) (hb : α < 2)
    (hs : ContDiff ℝ ∞ χ) (hχ : Vanishing χ) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : List Axis) (x y : ℝ), |x| ≤ π →
      |productJet α i χ w x y| ≤ C * fac (w.length+i) := by
  induction i generalizing χ with
  | zero =>
    obtain ⟨M,hM⟩ := (show IsCompact (Icc (-π) π) from isCompact_Icc).exists_bound_of_continuousOn
      hs.continuous.continuousOn
    have hc := GraphKernel.greenConstant_pos ha hb
    refine ⟨max M 0 * (16 * GraphKernel.greenConstant α),by positivity,fun w x y hx => ?_⟩
    exact product_bound_zero ha hb hχ (le_max_right _ _) ((hM x (abs_le.mp hx)).trans
      (le_max_left _ _)) w y
  | succ i ih =>
    obtain ⟨A,hA,hA'⟩ := ih (contDiff_infty_iff_deriv.mp hs).2 hχ.deriv
    obtain ⟨B,hB,hB'⟩ := ih hs hχ
    refine ⟨A+B,add_nonneg hA hB,fun w x y hx => ?_⟩
    have h₁ := (hA' w x y hx).trans (mul_le_mul_of_nonneg_left (fac_le _) hA)
    have h₂ := hB' (w++[.h]) x y hx
    rw [List.length_append,show [Axis.h].length = 1 by rfl,show w.length+1+i=w.length+i+1 by omega] at h₂
    rw [productJet,add_mul,← Nat.add_assoc]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- j vertical differentiations, followed by i horizontal ones. -/
def letters (i j : ℕ) : List Axis :=
  List.replicate j .v ++ List.replicate i .h

def unitMixed (α : ℝ) (χ : ℝ → ℝ) (i j : ℕ) (x y : ℝ) : ℝ :=
  correctionJet α (letters i j) x y + productJet α i χ (List.replicate j .v) x y

theorem unitMixed_horizontal (ha : 1 < α) (hb : α < 2)
    (hs : ContDiff ℝ ∞ χ) (hχ : Vanishing χ) (hx : x ∈ margin) (hy : y ∈ margin) (i j : ℕ) :
    HasDerivAt (fun t => unitMixed α χ i j t y) (unitMixed α χ (i+1) j x y) x := by
  have he : letters (i+1) j = letters i j ++ [.h] := by
    rw [letters,letters,List.replicate_succ',List.append_assoc]
  simp only [unitMixed,he]
  exact (correctionJet_deriv ha hb hx hy (letters i j)).1.add
    (product_horizontal α hs hχ i _ x y)

theorem unitMixed_vertical (ha : 1 < α) (hb : α < 2)
    (hχ : Vanishing χ) (hx : x ∈ margin) (hy : y ∈ margin) (j : ℕ) :
    HasDerivAt (fun t => unitMixed α χ 0 j x t) (unitMixed α χ 0 (j+1) x y) y := by
  simp only [unitMixed,letters,List.replicate_zero,List.append_nil,List.replicate_succ']
  exact (correctionJet_deriv ha hb hx hy (List.replicate j .v)).2.add
    (product_vertical α hχ _ x y)

theorem unitMixed_zero (ha : 1 < α) (hb : α < 2) (χ : ℝ → ℝ)
    (hx : x ∈ margin) (hy : y ∈ margin) :
    unitMixed α χ 0 0 x y = correction α x y + χ x * G α x y := by
  simp only [unitMixed,letters,List.replicate_zero,List.append_nil,productJet,planeJet_nil,
    correctionJet_nil ha hb hx hy]

private theorem fac_split (i j : ℕ) :
    fac (j+i) ≤ (24^i * i.factorial:ℝ) * 24^j * j.factorial := by
  have h : ((j+i).factorial:ℝ) ≤ 2^(j+i) * j.factorial * i.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial j i).symm.trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))
  unfold fac
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (12:ℝ)^(j+i))).trans_eq ?_
  rw [show (24:ℝ) = 12*2 by norm_num,pow_add,pow_add,mul_pow,mul_pow]
  ring

theorem unitMixed_bound (ha : 1 < α) (hb : α < 2)
    (hs : ContDiff ℝ ∞ χ) (hχ : Vanishing χ) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (x y : ℝ), |x| ≤ π → |y| < π →
      |unitMixed α χ i j x y| ≤ C * 24^j * j.factorial := by
  obtain ⟨A,hA,hA'⟩ := product_bound ha hb hs hχ i
  have hc := correctionConstant_nonneg ha hb
  refine ⟨(1+correctionConstant α+A) * (24^i * i.factorial),by positivity,fun j x y hx hy => ?_⟩
  have h₁ := correctionJet_bound ha hb hx hy (letters i j)
  have he : (letters i j).length = j+i := by simp [letters]
  rw [he] at h₁
  have h₂ := hA' (List.replicate j .v) x y hx
  rw [List.length_replicate] at h₂
  have h₃ : |correctionJet α (letters i j) x y| ≤ (1+correctionConstant α) * fac (j+i) := by
    rw [fac,← mul_assoc]
    apply h₁.trans
    gcongr <;> linarith
  unfold unitMixed
  apply (abs_add_le _ _).trans
  apply (add_le_add h₃ h₂).trans
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (fac_split i j) (by positivity)).trans_eq (by ring)

end GsqgSingular.Riesz
