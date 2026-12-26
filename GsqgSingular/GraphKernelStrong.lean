/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelBounds

@[expose] public section

/-!
# A prescribed free input at every order

For the differentiated linearization (nl:strong), one slot remains
distinguished regardless of the distribution of vertical derivatives.
Each other slot may use its extra vertical derivative and is measured
by the same sum of first-order norms as in the paper.
-/

noncomputable section
open MeasureTheory Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} [Fintype ι] {m : ℕ} {ε ω : ℝ}

/-- Distribute the horizontal weight among all the inputs. -/
theorem spread_P (k : ι → ℝ) :
    P 1 (∑ i, k i) ≤ ∏ i, P 1 (k i) := by
  classical
  suffices ∀ s : Finset ι, P 1 (∑ i ∈ s, k i) ≤ ∏ i ∈ s, P 1 (k i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (P_le_mul zero_le_one ..).trans (mul_le_mul_of_nonneg_left ih
      (P_nonneg zero_le_one _))

theorem spread [DecidableEq ι] (k : ι → ℝ) (i : ι) {h : ℕ} (hh : h ≤ m)
    {a : ℝ} {b : ι → ℝ} (ha : 0 ≤ a) (hb : ∀ j, 0 ≤ b j) :
    P 1 (∑ l, k l)^h * (a * ∏ j ∈ Finset.univ.erase i, b j) ≤
      P 1 (k i)^h * a * ∏ j ∈ Finset.univ.erase i, P 1 (k j)^m * b j := by
  have hu := pow_le_pow_left₀ (P_nonneg zero_le_one _) (spread_P k) h
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_pow, ← Finset.prod_pow] at hu
  refine (mul_le_mul_of_nonneg_right hu (mul_nonneg ha
    (Finset.prod_nonneg fun j _ => hb j))).trans ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) ha)
  exact Finset.prod_le_prod₀
    (fun j _ => mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (hb _))
    (fun j _ => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_P zero_le_one _) hh) (hb _))

def highSum (ω k : ℝ) (v : Jet (domain ε) (m+1)) :=
  ∑ r : Fin (m+1), A ω k (derivativeCLM _ (m+1) (show r.val+1 ≤ m+1 from r.isLt) v)

def high (ω k : ℝ) (v : Jet (domain ε) (m+1)) := P 1 k^m * highSum ω k v

def partialCost (k : ℝ) (u : Jet (domain ε) m) (r : ℕ) :=
  ∑ j ∈ Finset.range (r+1), P 1 k ^ (m-j) * ‖component _ _ j u‖

theorem highSum_nonneg (hω : 0 ≤ ω) (k : ℝ) (v : Jet (domain ε) (m+1)) :
    0 ≤ highSum ω k v := Finset.sum_nonneg fun _ _ => A_nonneg hω _ _

theorem high_nonneg (hω : 0 ≤ ω) (k : ℝ) (v : Jet (domain ε) (m+1)) :
    0 ≤ high ω k v :=
  mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (highSum_nonneg hω k v)

theorem partialCost_nonneg (k : ℝ) (u : Jet (domain ε) m) (r : ℕ) :
    0 ≤ partialCost k u r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (norm_nonneg _)

theorem partialCost_le (k : ℝ) (u : Jet (domain ε) m) {r j : ℕ} (hj : j ≤ r) :
    P 1 k ^ (m-r) * ‖component _ _ j u‖ ≤ partialCost k u r := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_P zero_le_one k)
    (Nat.sub_le_sub_left hj m)) (norm_nonneg _)).trans ?_
  exact Finset.single_le_sum (f := fun i => P 1 k ^ (m-i) * ‖component _ _ i u‖)
    (fun _ _ => mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem high_delta (hω : 0 ≤ ω) (hε : ε ≤ 1/10) (k : ℝ) (v : Jet (domain ε) (m+1))
    {j : ℕ} (hj : j ≤ m) {y : ℝ} {z : Point} (hy : y ∈ domain ε) (hz : y-z.2 ∈ domain ε) :
    ‖delta ω k y (value j v) z‖ ≤ 2 * highSum ω k v * PV.radius z := by
  let i : Fin (m+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let u : Jet (domain ε) 1 := derivativeCLM _ _ (show i.val+1 ≤ m+1 from i.isLt) v
  have he : value j v = value 0 u := by
    unfold value u
    rw [component_eq _ _ (Nat.le_succ_of_le hj), component_eq _ _ (Nat.zero_le _),
      coord_derivativeCLM]
    rfl
  have hA : A ω k u ≤ highSum ω k v :=
    Finset.single_le_sum (f := fun r : Fin (m+1) =>
      A ω k (derivativeCLM _ (m+1) (show r.val+1 ≤ m+1 from r.isLt) v))
      (fun _ _ => A_nonneg hω _ _) (Finset.mem_univ i)
  rw [he]
  have hh := delta_le_A (k := k) (j := 0) (h := 0) hε hω u le_rfl hy hz
  rw [pow_zero, one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (by norm_num)) (PV.radius_nonneg _))

namespace Tuple
variable [DecidableEq ι] (T : Tuple ι m) (i : ι) (v : ι → Jet (domain T.ε) (m+1))

/-- Only the other slots need one more derivative. The auxiliary jet
v i may be taken to be zero. -/
def Extra : Prop := ∀ l ≠ i, ∀ j ≤ m, value j (T.u l) = value j (v l)

omit [Fintype ι] [DecidableEq ι] in
/-- For an input of order m+1, the inclusion into order m supplies every
compatibility condition used by the strong bounds. -/
theorem extra_of_inclusion
    (hv : ∀ l ≠ i, T.u l =
      derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (v l)) : T.Extra i v := by
  intro l hl j hj
  rw [hv l hl]
  unfold value
  rw [component_eq _ _ hj, component_eq _ _ (Nat.le_succ_of_le hj), coord_derivativeCLM]
  simp only [shiftIndices, Function.Embedding.coeFn_mk, Nat.zero_add]

def extraCost (j : Option ι → ℕ) (l : ι) :=
  if l = i then ‖component (domain T.ε) m (j (some i)) (T.u i)‖
  else highSum T.ω (T.k l) (v l)

theorem extra_erase (j : Option ι → ℕ) :
    (∏ l ∈ Finset.univ.erase i, T.extraCost i v j l) =
      ∏ l ∈ Finset.univ.erase i, highSum T.ω (T.k l) (v l) :=
  Finset.prod_congr rfl fun _ hl => ite_eq_right (Finset.mem_erase.mp hl).1

theorem extra_inputs (hv : T.Extra i v) {j : Option ι → ℕ} (hj : (∑ l, j l) ≤ m) :
    Inputs (domain T.ε) T.ω T.k (T.factors j) i 1 (T.extraCost i v j) := by
  refine ⟨fun _ => value_measurable _ _, le_rfl, ?_, ?_, ?_⟩
  · intro l
    unfold extraCost
    split
    · exact norm_nonneg _
    · exact highSum_nonneg T.scale _ _
  · intro y _ z _
    rw [extraCost, ite_eq_left rfl, one_mul]
    exact delta_free _ _ _ _ _ _
  · intro l hl y hy z hz
    have ht := (degree_le j (some l)).trans hj
    rw [extraCost, ite_eq_right hl, factors, hv l hl _ ht]
    exact high_delta T.scale T.upper _ _ ht hy hz

def kernelMass :=
  T.c*T.Q*8^Fintype.card ι * ∫ z, majorant T.α z ∂strip

omit [DecidableEq ι] in
theorem kernelMass_nonneg : 0 ≤ T.kernelMass := by
  have hc := T.hc
  have hQ := T.profile.nonneg
  exact mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg _))

/-- The differentiated coefficient before taking the multinomial sum. -/
theorem strong_part (hv : T.Extra i v) {j : Option ι → ℕ} {r : ℕ}
    (hr : r ≤ m) (hj : (∑ l, j l) = r) {y : ℝ} (hy : y ∈ domain T.ε) :
    P 1 (∑ l, T.k l)^(m-r) * ‖T.part j y‖ ≤
      T.kernelMass * (partialCost (T.k i) (T.u i) r *
        ∏ l ∈ Finset.univ.erase i, high T.ω (T.k l) (v l)) := by
  have hin := T.extra_inputs i v hv (hj.trans_le hr)
  have hq := T.weight.profile ((degree_le j none).trans (hj.trans_le hr))
  have hh := mode_bound T.ha T.hb T.hc T.cutoff T.bound hq hin hy
  rw [one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), T.extra_erase,
    extraCost, ite_eq_left rfl] at hh
  let a := ‖component (domain T.ε) m (j (some i)) (T.u i)‖
  let b l := highSum T.ω (T.k l) (v l)
  have hp := spread T.k i (Nat.sub_le m r) (show 0 ≤ a from norm_nonneg _)
    (show ∀ l, 0 ≤ b l from fun l => highSum_nonneg T.scale _ _)
  have hp' := hp.trans (mul_le_mul_of_nonneg_right
    (partialCost_le (T.k i) (T.u i) ((degree_le j (some i)).trans_eq hj))
    (Finset.prod_nonneg fun _ _ => high_nonneg T.scale _ _))
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (P_nonneg zero_le_one _) _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp' T.kernelMass_nonneg)
  unfold kernelMass a b
  ring

/-- The output weight P(k) is evaluated at scale one. The other inputs
pay exactly H_M, while the chosen slot uses only its first r+1 coordinates. -/
theorem strong_coord [Nonempty ι] (hv : T.Extra i v) (r : Fin (m+1)) :
    P 1 (∑ l, T.k l)^(m-r.val) * ‖coord (domain T.ε) m r T.output‖ ≤
      (Fintype.card ι + 1 : ℝ)^r.val *
      (T.kernelMass * (partialCost (T.k i) (T.u i) r.val *
        ∏ l ∈ Finset.univ.erase i, high T.ω (T.k l) (v l))) := by
  have hP := pow_pos (P_pos zero_le_one (∑ l, T.k l)) (m-r.val)
  have hB := T.kernelMass_nonneg
  have hC := partialCost_nonneg (T.k i) (T.u i) r.val
  have hH : 0 ≤ ∏ l ∈ Finset.univ.erase i, high T.ω (T.k l) (v l) :=
    Finset.prod_nonneg fun _ _ => high_nonneg T.scale _ _
  rw [mul_comm, ← le_div_iff₀ hP]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
  rw [le_div_iff₀ hP, mul_comm, T.output_leibniz]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hP.le).trans ?_
  rw [← total_multiplicity (ι := ι), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, Complex.norm_natCast, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (T.strong_part i v hv (Nat.le_of_lt_succ r.isLt)
    (mem_distributions.mp hj) y.property) (Nat.cast_nonneg _)

/-- The undifferentiated weighted estimate with P^M τ on the free slot. -/
theorem strong_tau (hv : T.Extra i v) :
    P 1 (∑ l, T.k l)^m * tau T.q T.base ≤
      T.kernelMass * (P 1 (T.k i)^m * tau T.q (value 0 (T.u i)) *
        ∏ l ∈ Finset.univ.erase i, high T.ω (T.k l) (v l)) := by
  have hin := T.extra_inputs i v hv (j := 0) (by simp)
  have hh := (mode_tau T.ha T.hb T.hc T.cutoff T.bound
    (isCompact_iff_compactSpace.mpr inferInstance) T.profile hin
    (fun y _ => value_le 0 (T.u i) y)).2
  rw [T.extra_erase] at hh
  have hp := spread T.k i (show m ≤ m from le_rfl)
    (show 0 ≤ tau T.q (value 0 (T.u i)) from Real.sqrt_nonneg _)
    (show ∀ l, 0 ≤ highSum T.ω (T.k l) (v l) from fun l => highSum_nonneg T.scale _ _)
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (P_nonneg zero_le_one _) _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp T.kernelMass_nonneg)
  simp only [kernelMass, factors, Pi.zero_apply]
  ring

end Tuple
end GsqgSingular.GraphKernel
