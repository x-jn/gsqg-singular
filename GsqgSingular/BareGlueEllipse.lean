/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueFrame

@[expose] public section

/-!
# Smooth nested cutoffs on moving ellipses
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue

variable {D d t B b G s χ W H : ℝ} {n i : ℕ} {x y v : Point}

/-- A single scalar comparison cutoff. The vertical coefficient is
allowed to increase slowly, so that the affine shear enters the
material derivative through a nonnegative quadratic form. -/
def quadratic (t B : ℝ) (x : Point) := (x.1/B)^2 + (1+t)*x.2^2

def frequency (D : ℝ) (n : ℕ) := (n:ℝ)/D^2

def level (D : ℝ) (n i : ℕ) (t B : ℝ) (x : Point) :=
  frequency D n * (quadratic t B x - 100*D^2) + 2*(i:ℝ)

def mask (D : ℝ) (n i : ℕ) (t B : ℝ) : Field :=
  fun x => 1 - smoothTransition (level D n i t B x)

theorem mask_mem (D : ℝ) (n i : ℕ) (t B : ℝ) (x : Point) :
    mask D n i t B x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

theorem mask_one (h : level D n i t B x ≤ 0) : mask D n i t B x = 1 := by
  rw [mask,smoothTransition.zero_of_nonpos h,sub_zero]

theorem mask_active (h : mask D n i t B x ≠ 0) : level D n i t B x < 1 :=
  lt_of_not_ge fun hh => h (by rw [mask,smoothTransition.one_of_one_le hh,sub_self])

theorem frequency_bound (hD : 0 < D) (hn : 1 ≤ n) :
    1 ≤ frequency D n * D^2 := by
  rw [frequency,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast hn

theorem frequency_pos (hD : 0 < D) (hn : 1 ≤ n) : 0 < frequency D n :=
  div_pos (by exact_mod_cast (show 0 < n from hn)) (by positivity)


theorem mask_inside (hD : 0 < D) (hn : 1 ≤ n) (hi : i ≤ n)
    (ht : t ∈ Icc (0:ℝ) 1) (hb : 1 ≤ B) (hx : ‖x‖ ≤ 5*D) :
    mask D n i t B x = 1 := by
  have h₁ : |x.1/B| ≤ 5*D := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
    exact (div_le_self (abs_nonneg _) hb).trans ((norm_fst_le x).trans hx)
  have h₂ : |x.2| ≤ 5*D := (norm_snd_le x).trans hx
  have h₃ : quadratic t B x ≤ 75*D^2 := by
    have hq := sq_le_sq.mpr (h₁.trans (le_abs_self _))
    have hr := sq_le_sq.mpr (h₂.trans (le_abs_self _))
    unfold quadratic
    linarith only [hq,hr,mul_le_mul_of_nonneg_right ht.2 (sq_nonneg x.2)]
  have h₄ : frequency D n * D^2 = (n:ℝ) := div_mul_cancel₀ _ (by positivity)
  apply mask_one
  unfold level
  linarith only [mul_le_mul_of_nonneg_left h₃ (frequency_pos hD hn).le,
    h₄,(show (i:ℝ) ≤ n by exact_mod_cast hi),Nat.cast_nonneg (α := ℝ) n]


theorem mask_active_bound (hD : 0 < D) (hn : 1 ≤ n)
    (ht : 0 ≤ t) (h : mask D n i t B x ≠ 0) :
    |x.1/B| ≤ 11*D ∧ |x.2| ≤ 11*D := by
  have h₀ := mask_active h
  have h₁ : quadratic t B x ≤ 101*D^2 := by
    apply le_of_mul_le_mul_left _ (frequency_pos hD hn)
    unfold level at h₀
    linarith only [h₀,frequency_bound hD hn,Nat.cast_nonneg (α := ℝ) i]
  unfold quadratic at h₁
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith [sq_nonneg x.2,mul_nonneg ht (sq_nonneg x.2),sq_nonneg D]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith [sq_nonneg (x.1/B),mul_nonneg ht (sq_nonneg x.2),sq_nonneg D]

theorem mask_support (hD : 0 < D) (hn : 1 ≤ n) (ht : 0 ≤ t) (hb : 1 ≤ B)
    (hB : B ≤ W) (h : mask D n i t B x ≠ 0) : ‖x‖ ≤ 11*D*W := by
  obtain ⟨h₁,h₂⟩ := mask_active_bound hD hn ht h
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hb),
    div_le_iff₀ (zero_lt_one.trans_le hb)] at h₁
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h₁.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
    (h₂.trans (le_mul_of_one_le_right (by positivity) (hb.trans hB)))


theorem displacement {u v : ℝ} (hd : 0 ≤ d) (he : d ≤ D)
    (hu : |u| ≤ 11*D) (hv : |u-v| ≤ d) :
    v^2-u^2 ≤ 23*D*d := by
  have ha : |v| ≤ 12*D := by
    linarith [abs_sub_abs_le_abs_sub v u,abs_sub_comm v u]
  have hb : |u+v| ≤ 23*D := (abs_add_le _ _).trans (by linarith)
  have hc := mul_le_mul hb hv (abs_nonneg _) (by linarith)
  rw [← abs_mul] at hc
  linarith [(abs_le.mp hc).1]

theorem quadratic_near (hD : 0 < D) (hd : 0 ≤ d) (hD' : d ≤ D)
    (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) 1) (hb : 1 ≤ B)
    (h : mask D n i t B x ≠ 0) (hy : ‖x-y‖ ≤ d) :
    quadratic t B y - quadratic t B x ≤ 69*D*d := by
  obtain ⟨h₁,h₂⟩ := mask_active_bound hD hn ht.1 h
  have h₃ : |x.1/B-y.1/B| ≤ d := by
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
    exact (div_le_self (abs_nonneg _) hb).trans ((norm_fst_le (x-y)).trans hy)
  have h₄ : |x.2-y.2| ≤ d := (norm_snd_le (x-y)).trans hy
  have h₅ := displacement hd hD' h₁ h₃
  have h₆ := mul_le_mul_of_nonneg_left (displacement hd hD' h₂ h₄)
    (show 0 ≤ 1+t by linarith [ht.1])
  have h₇ := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 23*D*d by positivity)
  unfold quadratic
  linarith only [h₅,h₆,h₇]


theorem mask_neighbor (hD : 0 < D) (hd : 0 ≤ d) (hn : 1 ≤ n)
    (hbudget : 69*n*d ≤ D)
    (ht : t ∈ Icc (0:ℝ) 1) (hb : 1 ≤ B)
    (h : mask D n (i+1) t B x ≠ 0) (hy : ‖x-y‖ ≤ d) :
    mask D n i t B y = 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : d ≤ D := by
    linarith only [hbudget,mul_le_mul_of_nonneg_right hn' hd,hd]
  have hi : frequency D n * (69*D*d) ≤ 1 := by
    rw [frequency,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbudget hD.le]
  have hh := (mul_le_mul_of_nonneg_left (quadratic_near hD hd hd' hn ht hb h hy)
    (frequency_pos hD hn).le).trans hi
  have he := mask_active h
  apply mask_one
  unfold level at he ⊢
  push_cast at he
  linarith only [hh,he]

end GsqgSingular.BareGlue
