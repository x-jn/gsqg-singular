/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelBounds

@[expose] public section

/-!
# Smallness only in first order

A common parameter t ≥ 1 multiplies the cost of each derivative.
Because at most m orders are assigned, the extra factor never exceeds
t^m, independently of the arity. The majorant of an uncharged input
is its first-order mass plus 1/t of its order-m mass. This lets one
sum the differentiated potential for arbitrary finite higher moments.
-/

noncomputable section
open MeasureTheory Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} {m : ℕ} {t ω ε : ℝ}

def firstJet (hm : 0 < m) (u : Jet (domain ε) m) : Jet (domain ε) 1 :=
  derivativeCLM _ _ (show 0+1 ≤ m from hm) u

theorem firstJet_value (hm : 0 < m) (u : Jet (domain ε) m) :
    value 0 (firstJet hm u) = value 0 u := by
  unfold value firstJet
  rw [component_eq _ _ (Nat.zero_le _), component_eq _ _ (Nat.zero_le _),
    coord_derivativeCLM]
  rfl

theorem firstJet_bound (hm : 0 < m) (hω : 0 ≤ ω) (k : ℝ) (u : Jet (domain ε) m) :
    A ω k (firstJet hm u) ≤ A ω k u := by
  simpa only [pow_zero,one_mul,firstJet] using derivative_le_A (h := 0) hω k u
    (show 0+1 ≤ m from hm) (by omega)

def tameCost (hm : 0 < m) (t ω k : ℝ) (u : Jet (domain ε) m) : ℝ :=
  A ω k (firstJet hm u) + A ω k u / t

theorem tameCost_nonneg (hm : 0 < m) (ht : 1 ≤ t) (hω : 0 ≤ ω)
    (k : ℝ) (u : Jet (domain ε) m) : 0 ≤ tameCost hm t ω k u :=
  add_nonneg (A_nonneg hω _ _) (div_nonneg (A_nonneg hω _ _) (zero_le_one.trans ht))

theorem tameCost_first (hm : 0 < m) (ht : 1 ≤ t) (hω : 0 ≤ ω)
    (k : ℝ) (u : Jet (domain ε) m) : A ω k (firstJet hm u) ≤ tameCost hm t ω k u :=
  le_add_of_nonneg_right (div_nonneg (A_nonneg hω _ _) (zero_le_one.trans ht))

theorem tameCost_high (hm : 0 < m) (ht : 1 ≤ t) (hω : 0 ≤ ω)
    (k : ℝ) (u : Jet (domain ε) m) {r : ℕ} (hr : 1 ≤ r) :
    A ω k u ≤ t^r * tameCost hm t ω k u := by
  have ht' := zero_lt_one.trans_le ht
  rw [tameCost]
  calc
    _ = t * (A ω k u / t) := (mul_div_cancel₀ _ ht'.ne').symm
    _ ≤ _ := mul_le_mul (le_self_pow₀ ht (Nat.one_le_iff_ne_zero.mp hr))
      (le_add_of_nonneg_left (A_nonneg hω _ _))
      (div_nonneg (A_nonneg hω _ _) ht'.le) (pow_nonneg ht'.le _)

variable {h r : ℕ} {y : ℝ} {z : Point}

theorem tame_free (hm : 0 < m) (ht : 1 ≤ t) (hω : 0 ≤ ω)
    (k : ℝ) (u : Jet (domain ε) m) (hr : r+h ≤ m) (y : ℝ) (z : Point) :
    P ω k^h * ‖delta ω k y (value r u) z‖ ≤
      2 * (t^(r+h) * tameCost hm t ω k u) := by
  rcases Nat.eq_zero_or_pos (r+h) with hz|hz
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
    rw [← firstJet_value hm u, pow_zero, one_mul, Nat.zero_add, pow_zero, one_mul]
    have hh := delta_free_le_A (h := 0) (j := 0) hω (firstJet hm u) (Nat.zero_le _) k y z
    rw [pow_zero, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (tameCost_first hm ht hω k u) (by norm_num))
  exact (delta_free_le_A hω u hr k y z).trans
    (mul_le_mul_of_nonneg_left (tameCost_high hm ht hω k u hz) (by norm_num))

theorem tame_rest (hm : 0 < m) (ht : 1 ≤ t) (hω : 0 ≤ ω) (hε : ε ≤ 1/10)
    (k : ℝ) (u : Jet (domain ε) m) (hr : r+1 ≤ m)
    (hy : y ∈ domain ε) (hz : y-z.2 ∈ domain ε) :
    ‖delta ω k y (value r u) z‖ ≤ 2 * (t^r * tameCost hm t ω k u) * PV.radius z := by
  rcases Nat.eq_zero_or_pos r with rfl|hr'
  · rw [← firstJet_value hm u, pow_zero, one_mul]
    have hh := delta_le_A (k := k) (h := 0) (j := 0) hε hω (firstJet hm u) le_rfl hy hz
    rw [pow_zero, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tameCost_first hm ht hω k u) (by norm_num))
      (PV.radius_nonneg _))
  have hh := delta_le_A (k := k) (h := 0) (j := r) hε hω u hr hy hz
  rw [pow_zero, one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tameCost_high hm ht hω k u hr') (by norm_num))
    (PV.radius_nonneg _))

namespace Tuple
variable [Fintype ι] [DecidableEq ι] (T : Tuple ι m)

def budget (t : ℝ) (l : ι) := tameCost T.order t T.ω (T.k l) (T.u l)

def charge (t : ℝ) (i : ι) (j : Option ι → ℕ) (h : ℕ) (l : ι) :=
  t^(j (some l) + if l=i then h else 0) * T.budget t l

omit [Fintype ι] in
theorem charged_inputs (ht : 1 ≤ t) (i : ι) (j : Option ι → ℕ) (hi : j (some i)+h ≤ m)
    (hl : ∀ l, l ≠ i → j (some l)+1 ≤ m) :
    Inputs (domain T.ε) T.ω T.k (T.factors j) i (P T.ω (T.k i)^h) (T.charge t i j h) := by
  refine ⟨fun _ => value_measurable _ _, one_le_pow₀ (one_le_P T.scale _), ?_, ?_, ?_⟩
  · intro l
    exact mul_nonneg (pow_nonneg (zero_le_one.trans ht) _)
      (tameCost_nonneg T.order ht T.scale _ _)
  · intro y _ z _
    rw [charge, ite_eq_left rfl]
    exact tame_free T.order ht T.scale _ _ hi y z
  · intro l hli y hy z hz
    rw [charge, ite_eq_right hli, Nat.add_zero]
    exact tame_rest T.order ht T.scale T.upper _ _ (hl l hli) hy hz

omit [DecidableEq ι] in
theorem budget_prod_nonneg (ht : 1 ≤ t) : 0 ≤ ∏ l, T.budget t l :=
  Finset.prod_nonneg fun _ _ => tameCost_nonneg T.order ht T.scale _ _

theorem charge_prod (ht : 1 ≤ t) (i : ι) (j : Option ι → ℕ) (hj : (∑ l, j l) + h ≤ m) :
    (∏ l, T.charge t i j h l) ≤ t^m * ∏ l, T.budget t l := by
  unfold charge
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht ?_) (T.budget_prod_nonneg ht)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ i (fun _ => h), ite_eq_left (Finset.mem_univ _)]
  rw [Fintype.sum_option] at hj
  omega

/-- A bound with a common low-order threshold for every m. -/
theorem tame [Nonempty ι] (ht : 1 ≤ t) :
    A T.ω (∑ l, T.k l) T.output ≤ (m+1:ℝ)*(Fintype.card ι + 1:ℝ)^m *
      (T.c * T.Q * 8^Fintype.card ι * (t^m * ∏ l, T.budget t l) *
        ∫ z, majorant T.α z ∂strip) := by
  have hQ := T.profile.nonneg
  have hc := T.hc
  have hp := T.budget_prod_nonneg ht
  have hi : 0 ≤ ∫ z, majorant T.α z ∂strip := integral_nonneg (majorant_nonneg _)
  refine A_of_free T.scale T.k T.order T.output (by positivity)
    (fun j y => T.part j y) T.output_leibniz ?_
  intro r j hj i hfree hrest y
  have hsum := mem_distributions.mp hj
  have hj' := hsum.trans_le (Nat.le_of_lt_succ r.isLt)
  refine (mode_bound T.ha T.hb T.hc T.cutoff T.bound
    (T.weight.profile ((degree_le j none).trans hj'))
    (T.charged_inputs ht i j hfree hrest) y.property).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (T.charge_prod ht i j (by omega)) (by positivity)) hi

end Tuple
end GsqgSingular.GraphKernel
