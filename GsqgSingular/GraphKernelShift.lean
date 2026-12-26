/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelBounds

@[expose] public section

/-!
# A first frequency moment in the finite-cutoff commutator

Shifting the input frequencies kᵢ by ξᵢ amounts to multiplying those
inputs by horizontal characters. Pulling every character to the output
changes the mode by a quantity controlled by the first moment of the
shifts. When the distinguished difference occurs outside the free
input, the factor |r| in the shifted phase pays for the missing order.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} {m : ℕ} {α c ε Q d ω y : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

theorem prod_change {f g : ι → ℂ} {B t : ι → ℝ}
    (hf : ∀ j, ‖f j‖ ≤ B j) (hg : ∀ j, ‖g j‖ ≤ B j) (ht : ∀ j, 0 ≤ t j)
    (hfg : ∀ j, ‖f j - g j‖ ≤ t j * B j) (s : Finset ι) :
    ‖(∏ j ∈ s, f j) - ∏ j ∈ s, g j‖ ≤ (∑ j ∈ s, t j) * ∏ j ∈ s, B j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hB : ∀ j, 0 ≤ B j := fun j => (norm_nonneg _).trans (hf j)
    have hp : ‖∏ j ∈ s, f j‖ ≤ ∏ j ∈ s, B j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.sum_insert hi]
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    rw [show f i * F - g i * G = (f i - g i) * F + g i * (F - G) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hfg i) hp (norm_nonneg _) (mul_nonneg (ht i) (hB i)))
      (mul_le_mul (hg i) ih (norm_nonneg _) (hB i))).trans_eq ?_
    ring

theorem delta_shift (hω : 0 ≤ ω) (k ξ y : ℝ) (u : ℝ → ℂ) (z : Point) :
    ‖delta ω (k+ξ) y u z - delta ω k y u z‖ ≤
      ω * |ξ| * |z.1| * ‖u (y-z.2)‖ := by
  let e := fun k => Complex.exp (Complex.I * (↑(-(ω*k*z.1)) : ℂ))
  have he : e (k+ξ) = e k * e ξ := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hl : ‖e ξ - 1‖ ≤ ω * |ξ| * |z.1| := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg hω]
  have hu : ‖e k‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [show delta ω (k+ξ) y u z - delta ω k y u z =
      -(e k * (e ξ - 1) * u (y-z.2)) by
    change u y - e (k+ξ)*u (y-z.2) - (u y - e k*u (y-z.2)) = _
    rw [he]
    ring]
  rw [norm_neg, norm_mul, norm_mul, hu, one_mul]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

variable {r h : ℕ} {z : Point}

theorem delta_shift_free (hω : 0 ≤ ω) (k ξ y : ℝ) (u : Jet (domain ε) m)
    (hr : r+h ≤ m) (hd : |z.1| ≤ d) :
    let B := P ω ξ * (2*A ω k u / P ω k^h)
    let D := fun x => delta ω x y (value r u) z
    ‖D (k+ξ)‖ ≤ B ∧ ‖D k‖ ≤ B ∧ ‖D (k+ξ) - D k‖ ≤ d*ω*|ξ| * B := by
  intro B D
  have hw := pow_pos (P_pos hω k) h
  have ha := A_nonneg hω k u
  have hB : 2*A ω k u / P ω k^h ≤ B :=
    le_mul_of_one_le_left (by positivity) (one_le_P hω _)
  have hd' := (abs_nonneg _).trans hd
  have he (x : ℝ) : ‖D x‖ ≤ B := by
    refine le_trans ?_ hB
    rw [le_div_iff₀ hw]
    refine (mul_le_mul_of_nonneg_right (delta_free u r ω x y z) hw.le).trans ?_
    rw [mul_assoc, mul_comm _ (P ω k^h)]
    exact mul_le_mul_of_nonneg_left (component_le_A hω k u hr) (by norm_num)
  refine ⟨he _,he _,(delta_shift hω k ξ y _ z).trans ?_⟩
  have hv : ‖value r u (y-z.2)‖ ≤ B := by
    refine le_trans ?_ hB
    rw [le_div_iff₀ hw, mul_comm]
    exact (value_le_A hω k u hr _).trans (by linarith)
  have hh := mul_le_mul_of_nonneg_left hd (mul_nonneg hω (abs_nonneg ξ))
  exact mul_le_mul (hh.trans_eq (by ring)) hv (norm_nonneg _) (by positivity)

theorem delta_shift_rest (hω : 0 ≤ ω) (hε : ε ≤ 1/10) (k ξ : ℝ) (u : Jet (domain ε) m)
    (hr : r+1 ≤ m) (hy : y ∈ domain ε) (hz : y-z.2 ∈ domain ε) (hd : 1 ≤ d) :
    let B := P ω ξ * (2*A ω k u * PV.radius z)
    let D := fun x => delta ω x y (value r u) z
    ‖D (k+ξ)‖ ≤ B ∧ ‖D k‖ ≤ B ∧ ‖D (k+ξ) - D k‖ ≤ d*ω*|ξ| * B := by
  intro B D
  have hR := PV.radius_nonneg z
  have hA := A_nonneg hω k u
  have hB : 2*A ω k u * PV.radius z ≤ B :=
    le_mul_of_one_le_left (by positivity) (one_le_P hω _)
  have hg : ‖D k‖ ≤ 2*A ω k u * PV.radius z := by
    simpa only [pow_zero, one_mul, D, delta] using delta_le_A (k := k) (j := r) (h := 0)
      hε hω u hr hy hz
  have hfg : ‖D (k+ξ) - D k‖ ≤ ω*|ξ| * (2*A ω k u * PV.radius z) := by
    have hv : ‖value r u (y-z.2)‖ ≤ 2 * A ω k u := by
      have hh := value_le_A (h := 0) (i := r) hω k u (by omega) (y-z.2)
      rw [pow_zero, one_mul] at hh
      linarith
    refine (delta_shift hω k ξ y _ z).trans ?_
    rw [mul_assoc, mul_comm (2 * A ω k u)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (abs_first_le_radius ..) hv (norm_nonneg _) hR) (by positivity)
  refine ⟨?_, hg.trans hB, hfg.trans ?_⟩
  · refine (norm_le_norm_sub_add _ _).trans (le_trans (add_le_add hfg hg) ?_)
    exact le_of_eq (by unfold B P; ring)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hω hd)
      (abs_nonneg _)) hB (by positivity) (by positivity)

variable [Fintype ι] [DecidableEq ι]

def slots (B : ι → ℝ) (i : ι) (W R : ℝ) (l : ι) :=
  if l = i then 2 * B l / W else 2 * B l * R

theorem slots_prod (B : ι → ℝ) (i : ι) {W : ℝ} (hW : 0 < W) (R : ℝ) :
    W * ∏ j, slots B i W R j =
      2^Fintype.card ι * (∏ j, B j) * R^(Fintype.card ι - 1) := by
  let s := Finset.univ.erase i
  have he : ∏ j ∈ s, slots B i W R j = ∏ j ∈ s, 2*B j*R := by
    apply Finset.prod_congr rfl
    exact fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
  have hn : s.card = Fintype.card ι - 1 := by simp [s]
  have hn' : (2:ℝ)^Fintype.card ι = 2^(Fintype.card ι-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)]
  rw [← Finset.prod_erase_mul _ (slots B i W R) (Finset.mem_univ i), he, slots, ite_eq_left rfl,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hn,
    ← Finset.prod_erase_mul _ B (Finset.mem_univ i), hn']
  unfold s
  field_simp

def shiftPrice (ω d : ℝ) (ξ : ι → ℝ) :=
  (∑ j, d*ω*|ξ j|) * ∏ j, P ω (ξ j)

omit [DecidableEq ι] in
theorem shiftPrice_nonneg (hω : 0 ≤ ω) (hd : 1 ≤ d) (ξ : ι → ℝ) :
    0 ≤ shiftPrice ω d ξ := mul_nonneg
  (Finset.sum_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => P_nonneg hω _)

variable {i : ι} {k : ι → ℝ} {j : ι → ℕ} {u : ι → Jet (domain ε) m}

/-- The one free slot may be the shifted factor. The estimate keeps
the same total vertical and horizontal order as the unshifted one. -/
theorem prod_delta_shift (hε : ε ≤ 1/10) (hω : 0 ≤ ω) (hd : 1 ≤ d)
    (ξ : ι → ℝ) (hi : j i + h ≤ m) (hl : ∀ l, l ≠ i → j l + 1 ≤ m)
    (hy : y ∈ domain ε) (hz : y-z.2 ∈ domain ε) (hr : |z.1| ≤ d) :
    let D := fun (s : ι → ℝ) l => delta ω (s l) y (value (j l) (u l)) z
    P ω (k i)^h * ‖(∏ l, D (k+ξ) l) - ∏ l, D k l‖ ≤
      shiftPrice ω d ξ * (2^Fintype.card ι * (∏ l, A ω (k l) (u l)) *
        PV.radius z^(Fintype.card ι-1)) := by
  intro D
  let W := P ω (k i)^h
  let B := fun l => A ω (k l) (u l)
  let C := fun l => P ω (ξ l) * slots B i W (PV.radius z) l
  let t := fun l => d * ω * |ξ l|
  have hh (l : ι) : ‖D (k+ξ) l‖ ≤ C l ∧ ‖D k l‖ ≤ C l ∧
      ‖D (k+ξ) l - D k l‖ ≤ t l * C l := by
    by_cases hli : l = i
    · subst l
      simp only [C, slots]
      exact delta_shift_free hω (k i) (ξ i) y (u i) hi hr
    · simp only [C, slots, ite_eq_right hli]
      exact delta_shift_rest hω hε (k l) (ξ l) (u l) (hl l hli) hy hz hd
  have hW : 0 < W := pow_pos (P_pos hω _) _
  have ht : ∀ l, 0 ≤ t l := fun l => by unfold t; positivity
  have hp := prod_change (fun l => (hh l).1) (fun l => (hh l).2.1) ht
    (fun l => (hh l).2.2) Finset.univ
  refine (mul_le_mul_of_nonneg_left hp hW.le).trans_eq ?_
  unfold C
  rw [Finset.prod_mul_distrib, ← slots_prod B i hW]
  unfold shiftPrice t
  ring

omit [DecidableEq ι] in
theorem modeDensity_shift (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : ∀ r, |χ r| ≤ 1) (hs : ∀ r, χ r ≠ 0 → |r| ≤ d)
    (hq : Profile (domain ε) q Q) (hε : ε ≤ 1/10) (hω : 0 ≤ ω) (hd : 1 ≤ d)
    (ξ : ι → ℝ) (hi : j i + h ≤ m) (hl : ∀ l, l ≠ i → j l + 1 ≤ m)
    (hy : y ∈ domain ε) (z : Point) :
    let F := fun s => modeDensity α c χ q ω s (fun l => value (j l) (u l)) y z
    P ω (k i)^h * ‖F (k+ξ) - F k‖ ≤
      shiftPrice ω d ξ * (c * Q * 8^Fintype.card ι * ∏ l, A ω (k l) (u l)) *
        majorant α z := by
  classical
  intro F
  let K := coefficient (Fintype.card ι - 1) α c χ q y z
  let D := fun (s : ι → ℝ) => ∏ l, delta ω (s l) y (value (j l) (u l)) z
  let S := shiftPrice ω d ξ
  let H := 2^Fintype.card ι * ∏ l, A ω (k l) (u l)
  have hS := shiftPrice_nonneg hω hd ξ
  have hA : 0 ≤ ∏ l, A ω (k l) (u l) :=
    Finset.prod_nonneg fun _ _ => A_nonneg hω _ _
  have hQ := hq.nonneg
  have hM := majorant_nonneg α z
  change P ω (k i)^h * ‖K * D (k+ξ) - K * D k‖ ≤ _
  rw [← mul_sub, norm_mul, mul_left_comm]
  by_cases hK : K = 0
  · rw [hK, norm_zero, zero_mul]
    positivity
  have hz : y-z.2 ∈ domain ε := by
    by_contra hn
    exact hK (hq.coefficient_zero _ _ _ _ hn)
  have hr : |z.1| ≤ d := hs _ (fun hn => hK (by simp [K, coefficient, hn]))
  have hD := prod_delta_shift (k := k) (u := u) hε hω hd ξ hi hl hy hz hr
  have hk := (coefficient_bound (Fintype.card ι - 1) q ha hb hc hχ y z).trans
    (mul_le_mul_of_nonneg_right (hq.bound _) (mul_nonneg (by positivity) hM))
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
  have he : (8:ℝ)^Fintype.card ι = (4 * 4^(Fintype.card ι-1)) * 2^Fintype.card ι := by
    rw [show (8:ℝ) = 4*2 by norm_num, mul_pow, mul_comm (4:ℝ) (4^_), ← pow_succ, hn]
  refine (mul_le_mul_of_nonneg_left hD (norm_nonneg K)).trans ?_
  have hSH : 0 ≤ S * H := by unfold S H; positivity
  calc
    _ = (‖K‖ * PV.radius z^(Fintype.card ι-1)) * (S*H) := by unfold S H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hSH
    _ = _ := by rw [he]; unfold H S majorant; ring

omit [DecidableEq ι] in
theorem mode_shift (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχm : Measurable χ) (hχ : ∀ r, |χ r| ≤ 1) (hs : ∀ r, χ r ≠ 0 → |r| ≤ d)
    (hq : Profile (domain ε) q Q) (hε : ε ≤ 1/10) (hω : 0 ≤ ω) (hd : 1 ≤ d)
    (ξ : ι → ℝ) (hi : j i + h ≤ m) (hl : ∀ l, l ≠ i → j l + 1 ≤ m)
    (hy : y ∈ domain ε) :
    let F := fun s => mode α c χ q ω s (fun l => value (j l) (u l)) y
    P ω (k i)^h * ‖F (k+ξ) - F k‖ ≤
      shiftPrice ω d ξ * (c * Q * 8^Fintype.card ι * ∏ l, A ω (k l) (u l)) *
        ∫ z, majorant α z ∂strip := by
  intro F
  have hint (s : ι → ℝ) := modeDensity_integrable ha hb hc hχm hχ hq
    (jet_inputs hε hω s u j i hi hl) hy
  unfold F mode
  rw [← integral_sub (hint _) (hint _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (pow_nonneg (P_nonneg hω _) _)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono (((hint _).sub (hint _)).norm.const_mul _)
    ((majorant_integrable ha hb 3).const_mul _)
    (modeDensity_shift ha hb hc hχ hs hq hε hω hd ξ hi hl hy)

theorem A_shift (hω : 0 ≤ ω) (k ξ : ℝ) (u : Jet (domain ε) m) :
    A ω (k+ξ) u ≤ P ω ξ^m * A ω k u := by
  rw [A, A, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (pow_le_pow_left₀ (P_nonneg hω _) (P_le_mul hω k ξ) _).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_P hω _) (Nat.sub_le _ _))
    (pow_nonneg (P_nonneg hω _) _)

namespace Tuple
variable [Nonempty ι] (T : Tuple ι m)

abbrev shift (ξ : ι → ℝ) : Tuple ι m := {T with k := T.k + ξ}

/-- Extracting all the cutoff characters incurs a first moment in
the shifts. The extra P factors can be assigned to the cutoffs before
the frequency pushforward. -/
theorem shift_total (hd : 1 ≤ d) (hs : ∀ r, T.χ r ≠ 0 → |r| ≤ d) (ξ : ι → ℝ) :
    A T.ω (∑ l, (T.k + ξ) l) ((T.shift ξ).output - T.output) ≤
      P T.ω (∑ l, ξ l)^m * ((m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m *
        (shiftPrice T.ω d ξ * (T.c*T.Q*8^Fintype.card ι * ∏ l, A T.ω (T.k l) (T.u l)) *
          ∫ z, majorant T.α z ∂strip)) := by
  let S := T.shift ξ
  have hQ := T.profile.nonneg
  have hc := T.hc
  have hp : 0 ≤ ∏ l, A T.ω (T.k l) (T.u l) :=
    Finset.prod_nonneg fun _ _ => A_nonneg T.scale _ _
  have hi : 0 ≤ ∫ z, majorant T.α z ∂strip := integral_nonneg (majorant_nonneg _)
  have hξ := shiftPrice_nonneg T.scale hd ξ
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  refine (A_shift T.scale _ _ _).trans (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (P_nonneg T.scale _) _))
  refine A_of_free T.scale T.k T.order (S.output - T.output) (by positivity)
    (fun j y => S.part j y - T.part j y) ?_ ?_
  · intro r y
    rw [map_sub, sub_apply, S.output_leibniz, T.output_leibniz,
      ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  · intro r b hb i hfree hrest y
    have hj := (mem_distributions.mp hb).trans_le (Nat.le_of_lt_succ r.isLt)
    exact mode_shift T.ha T.hb T.hc T.cutoff T.bound hs
      (T.weight.profile ((degree_le b none).trans hj)) T.upper T.scale hd
      ξ (j := fun l => b (some l)) hfree hrest y.property

end Tuple
end GsqgSingular.GraphKernel
