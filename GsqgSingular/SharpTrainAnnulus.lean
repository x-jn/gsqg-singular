/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Symbol
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
# The logarithmic sum on a two-dimensional annulus

A square lattice shell is covered by eight copies of a single triangle.
The integral of the decreasing angular factor gives the leading coefficient
2π. The endpoint errors have a summable majorant.
-/

noncomputable section
open Finset Real
namespace GsqgSingular.SharpTrain

variable {R S n j : ℝ}

private theorem angular (hn : 0 < n) (hj : 0 ≤ j) :
    1 / (n^2 + (j+1)^2) ≤ (arctan ((j+1)/n) - arctan (j/n)) / n := by
  have hh : j/n < (j+1)/n := div_lt_div_of_pos_right (by linarith) hn
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope arctan
    (fun x => 1 / (1 + x^2)) hh continuous_arctan.continuousOn
    (fun x _ => hasDerivAt_arctan x)
  have hc₀ := (div_nonneg hj hn.le).trans hc.1.le
  have hs : 1 / (1 + ((j+1)/n)^2) ≤ 1 / (1 + c^2) :=
    one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hc₀ hc.2.le _) _)
  rw [he, show (j+1)/n-j/n = 1/n by ring] at hs
  refine le_trans ?_ ((div_le_div_of_nonneg_right hs (sq_nonneg n)).trans_eq ?_)
  · exact le_of_eq (by field_simp)
  · field_simp

private theorem row (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range (m+1), 1 / ((m:ℝ)^2+(j:ℝ)^2) ≤ 1 / (m:ℝ)^2 + (π/4)/m := by
  let a (j : ℕ) := arctan ((j:ℝ)/m)/(m:ℝ)
  have hn : 0 < (m:ℝ) := by positivity
  have h (j : ℕ) (_ : j ∈ range m) :
      1 / ((m:ℝ)^2+(↑(j+1:ℕ):ℝ)^2) ≤ a (j+1) - a j := by
    dsimp only [a]
    rw [← sub_div, Nat.cast_add, Nat.cast_one]
    exact angular hn (Nat.cast_nonneg _)
  have hs := sum_le_sum h
  rw [sum_range_sub, show a m = (π/4)/m by simp [a,hn.ne',arctan_one],
    show a 0 = 0 by simp [a], sub_zero] at hs
  rw [sum_range_succ', Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, add_comm]
  exact add_le_add le_rfl hs

private def cutoff (R S : ℝ) (n : ℕ) := log (max (R/2) (min (2*S) (n:ℝ)))
private def tailWeight (n : ℕ) := (1:ℝ) / max 1 (n:ℝ)

private theorem cutoff_mono (hR : 0 < R) (S : ℝ) (m : ℕ) :
    cutoff R S m ≤ cutoff R S (m+1) := by
  apply log_le_log (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  exact max_le_max le_rfl (min_le_min le_rfl (by simp))

private theorem tailWeight_anti (m : ℕ) : tailWeight (m+1) ≤ tailWeight m :=
  one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max le_rfl (by simp))

private theorem shell_estimate {m : ℕ} (hm : 0 < m)
    (hl : R ≤ 2*(m:ℝ)) (hu : (m:ℝ) ≤ S) :
    1 / (m:ℝ)^2 + (π/4)/m ≤
      (π/4) * (cutoff R S (m+1) - cutoff R S m) +
      (2*(1+π/4)) * (tailWeight m - tailWeight (m+1)) := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by positivity
  have he : 1/((m:ℝ)+1) ≤ log ((m:ℝ)+1)-log (m:ℝ) := by
    have h := log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
    rw [log_div hn.ne' (by positivity)] at h
    linarith only [h, show (m:ℝ)/(m+1) + 1/(m+1) = 1 by field_simp]
  have hf : 1/(m:ℝ)^2 ≤ 2*(1/(m:ℝ)-1/(m+1)) := by
    field_simp
    linarith
  have hq : 1/(m:ℝ)-1/(m+1) ≤ 1/(m:ℝ)^2 := by
    field_simp
    linarith
  simp only [cutoff, tailWeight, Nat.cast_add, Nat.cast_one,
    min_eq_right (show (m:ℝ)+1 ≤ 2*S by linarith),
    min_eq_right (show (m:ℝ) ≤ 2*S by linarith),
    max_eq_right (show R/2 ≤ (m:ℝ)+1 by linarith),
    max_eq_right (show R/2 ≤ (m:ℝ) by linarith), max_eq_right hp,
    max_eq_right (show 1 ≤ (m:ℝ)+1 by linarith)]
  have hb : 1/(m:ℝ) ≤ log ((m:ℝ)+1)-log (m:ℝ) + 2*(1/(m:ℝ)-1/(m+1)) := by
    linarith only [he,hq,hf]
  rw [show (π/4)/m = π/4 * (1/(m:ℝ)) by ring]
  linarith only [hf,mul_le_mul_of_nonneg_left hb (show 0 ≤ π/4 by positivity)]

private def shellTerm (R S : ℝ) (m j : ℕ) : ℝ :=
  if 0 < m ∧ R ≤ 2*(m:ℝ) ∧ (m:ℝ) ≤ S ∧ j ≤ m then 1 / ((m:ℝ)^2+(j:ℝ)^2) else 0

private theorem shellTerm_nonneg (R S : ℝ) (m j : ℕ) :
    0 ≤ shellTerm R S m j := by unfold shellTerm; split <;> positivity

private theorem one_shell (hR : 0 < R) (S : ℝ) (N m : ℕ) :
    ∑ j ∈ range N, shellTerm R S m j ≤
      (π/4) * (cutoff R S (m+1) - cutoff R S m) +
      (2*(1+π/4)) * (tailWeight m - tailWeight (m+1)) := by
  by_cases h : 0 < m ∧ R ≤ 2*(m:ℝ) ∧ (m:ℝ) ≤ S
  · rw [show ∑ j ∈ range N, shellTerm R S m j =
      ∑ j ∈ (range N).filter (fun j => j ≤ m), 1 / ((m:ℝ)^2+(j:ℝ)^2) by
        simp [sum_filter,shellTerm,h.1,h.2.1,h.2.2]]
    have ht : (range N).filter (fun j => j ≤ m) ⊆ range (m+1) :=
      fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
    exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans
      ((row m h.1).trans (shell_estimate h.1 h.2.1 h.2.2))
  · have hz (j : ℕ) (_ : j ∈ range N) : shellTerm R S m j = 0 := by
      unfold shellTerm
      apply ite_eq_right
      exact fun he => h ⟨he.1,he.2.1,he.2.2.1⟩
    rw [sum_eq_zero hz]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (cutoff_mono hR S m)))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (tailWeight_anti m)))

/-- Fixed additive loss in the lattice annulus estimate. -/
def annulusError := 2*π*log 4 + 16 + 4*π

theorem annulusError_pos : 0 < annulusError := by
  have h : 0 < log 4 := log_pos (by norm_num)
  unfold annulusError
  positivity

private theorem octant (hR : 0 < R) (hrs : R ≤ S) (N : ℕ) :
    8 * ∑ m ∈ range N, ∑ j ∈ range N, shellTerm R S m j ≤
      2*π*(log S-log R)+annulusError := by
  have hs := sum_le_sum (s := range N) (fun m _ => one_shell hR S N m)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub, sum_range_sub'] at hs
  have hp := hR.trans_le hrs
  have h₀ : cutoff R S 0 = log R - log 2 := by
    simp only [cutoff, Nat.cast_zero, min_eq_right (show 0 ≤ 2*S by positivity),
      max_eq_left (by positivity : 0 ≤ R/2), log_div hR.ne' (by norm_num : (2:ℝ) ≠ 0)]
  have hn : cutoff R S N ≤ log 2 + log S := by
    rw [← log_mul (by norm_num) hp.ne']
    exact log_le_log (lt_of_lt_of_le (by positivity : 0 < R/2) (le_max_left _ _))
      (max_le (by linarith) (min_le_left _ _))
  have ht : 0 ≤ tailWeight N := by unfold tailWeight; positivity
  have h₁ : tailWeight 0 = 1 := by norm_num [tailWeight]
  rw [h₀,h₁] at hs
  unfold annulusError
  rw [show log 4 = log 2 + log 2 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
  linarith only [hs, mul_le_mul_of_nonneg_left hn pi_pos.le,
    mul_nonneg (show 0 ≤ 1+π/4 by positivity) ht]

private abbrev Octant := Bool × Bool × Bool
private def width (x : Mode) := max x.1.natAbs x.2.natAbs
private def height (x : Mode) := min x.1.natAbs x.2.natAbs
private def tag (x : Mode) := (decide (x.1.natAbs ≤ x.2.natAbs),
  decide (0 ≤ x.1), decide (0 ≤ x.2))
private def index (x : Mode) := (width x, height x, tag x)

private theorem index_injective : Function.Injective index := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [index,width,height,tag,Prod.mk.injEq,decide_eq_decide] at h
  ext <;> simp only <;> omega

private theorem cast_natAbs (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

private theorem width_le (x : Mode) : (width x:ℝ) ≤ freq x := by
  simp only [width, Nat.cast_max, cast_natAbs]
  exact max_le (abs_fst_le_freq x) (abs_snd_le_freq x)

private theorem width_sq (x : Mode) :
    freq x ^ 2 = (width x:ℝ)^2 + (height x:ℝ)^2 := by
  rw [freq_sq]
  rcases le_total x.1.natAbs x.2.natAbs with h | h
  · rw [width,height,max_eq_right h,min_eq_left h,cast_natAbs,cast_natAbs,sq_abs,sq_abs,add_comm]
  · rw [width,height,max_eq_left h,min_eq_right h,cast_natAbs,cast_natAbs,sq_abs,sq_abs]

private theorem height_le (x : Mode) : height x ≤ width x :=
  (min_le_left _ _).trans (le_max_left _ _)

private theorem twice_width (x : Mode) : freq x ≤ 2*(width x:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [width_sq]
  have h : (height x:ℝ) ≤ (width x:ℝ) := by exact_mod_cast height_le x
  nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2, sq_nonneg (width x:ℝ)]

/-- Sharp leading constant, valid for arbitrary finite subsets of the annulus. -/
theorem annulus (hR : 0 < R) (hrs : R ≤ S) (s : Finset Mode)
    (hr : ∀ x ∈ s, R ≤ freq x) (hs : ∀ x ∈ s, freq x ≤ S) :
    ∑ x ∈ s, 1 / freq x ^ 2 ≤ 2*π*(log S-log R)+annulusError := by
  obtain ⟨N,hN⟩ := exists_nat_gt S
  let w (z : ℕ × ℕ × Octant) := shellTerm R S z.1 z.2.1
  let t := range N ×ˢ (range N ×ˢ (univ : Finset Octant))
  have sub : s.image index ⊆ t := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have he : width x < N := by exact_mod_cast ((width_le x).trans (hs x hx)).trans_lt hN
    exact mem_product.mpr ⟨mem_range.mpr he,mem_product.mpr
      ⟨mem_range.mpr ((height_le x).trans_lt he),mem_univ _⟩⟩
  have ih (x : Mode) (hx : x ∈ s) : 1 / freq x ^ 2 = w (index x) := by
    have hl := (hr x hx).trans (twice_width x)
    have hp : 0 < width x := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hl
      exact (not_le.mpr hR) hl
    rw [width_sq]
    exact (ite_eq_left ⟨hp,hl,(width_le x).trans (hs x hx),height_le x⟩).symm
  rw [sum_congr rfl ih, ← sum_image index_injective.injOn]
  refine (sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ => shellTerm_nonneg R S z.1 z.2.1)).trans ?_
  have he : ∑ z ∈ t, w z = 8 * ∑ m ∈ range N, ∑ j ∈ range N, shellTerm R S m j := by
    simp only [t,w,Finset.sum_product,Finset.sum_const,card_univ,Fintype.card_prod,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Finset.mul_sum]
    norm_num
  rw [he]
  exact octant hR hrs N

end GsqgSingular.SharpTrain
