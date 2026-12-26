/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedClock
public import GsqgSingular.CausalObservedRadial
public import GsqgSingular.CausalObservedScales

@[expose] public section

/-!
# Physical time control at the improved scale

The younger velocity is bounded by a telescoping sum of width
differences. Each observed matrix is Lipschitz at a rate bounded by
the square of its own scale, uniformly in the final index and clock.
No matrix identification is used.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.Causal.Observed
open Schauder FiniteHistory Scales PV
open LayerScale (Lengths Growth width)

variable {α δ A U H₀ ε a b c C first β s t K : ℝ} {n i : ℕ} {g : Lengths}

theorem telescope {V : ℕ → Point} {d : ℕ → ℝ} (h : i ≤ n)
    (hstep : ∀ j < n, ‖V (j+1)‖ ≤ K * (d j - d (j+1))) :
    ‖(∑ j ∈ Finset.range (n+1), V j) - (∑ j ∈ Finset.range (i+1), V j)‖ ≤ K * (d i - d n) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_range_succ (n := n+1), add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add (ih fun j hj => hstep _ (by omega))
      (hstep _ (Nat.lt_succ_self n))).trans_eq ?_)
    ring

def velocityCost (α : ℝ) := 6 / (α * (α - 1))

theorem velocityCost_pos (ha : 1 < α) : 0 < velocityCost α :=
  div_pos (by norm_num) (mul_pos (zero_lt_one.trans ha) (sub_pos.mpr ha))

theorem young_step (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hH : 1 ≤ H₀) (hU : 1 ≤ U)
    (hl : |a| * δ ^ (-α) ≤ 4 * H₀) (hsep : 8 * H₀ * U * δ ≤ ε)
    {f : Field} (hf : SmoothPeriodic f) (hb : ∀ y, f y ∈ Icc 0 1)
    (hd : ∀ y, δ * ‖fderiv ℝ f y‖ ≤ U) (x : Point) :
    ‖a • Synthesis.velocity α f x‖ ≤ velocityCost α * (ε - δ) := by
  have hC := velocityCost_pos ha
  have hU' := zero_lt_one.trans_le hU
  have hlow : 1 ≤ H₀ * U := one_le_mul_of_one_le_of_one_le hH hU
  have hd' : δ ≤ H₀ * U * δ := le_mul_of_one_le_left hδ.le hlow
  have hstep : (4 * H₀) * U * δ ≤ ε - δ := by linarith only [hsep, hd', hδ]
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (local_velocity ha hu hδ hf hb hU x (fun y _ => hd y)) (abs_nonneg a)).trans ?_
  calc
    _ = velocityCost α * (|a| * δ ^ (-α) * U * δ) := by
      rw [show 1-α = -α+1 by ring, Real.rpow_add_one hδ.ne']
      unfold velocityCost
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl hU'.le) hδ.le).trans hstep) hC.le

theorem shrink (hδ : 0 < δ) (hH : 1 ≤ H₀) (hU : 1 ≤ U)
    (hsep : 8 * H₀ * U * δ ≤ ε) : δ ≤ ε := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 8) hH) hU
  exact (le_mul_of_one_le_left hδ.le h).trans hsep

/-- Here A bounds the scaled first derivative in the inner region,
and `globalBound` is allowed everywhere. Only the older profiles require
the inner derivative bound and the plateau. -/
theorem radial_sum (ha : 1 < α) (hu : α < 2) (hA : 1 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ {b c C first β t : ℝ} {n i : ℕ} {g : Lengths}
      {W : ℕ → Window} {lo hi : ℕ → ℝ} (B : ℝ) (x : Trials W lo hi),
      1 ≤ b → 0 < first → 0 ≤ β → Growth b c C n g → i ≤ n → t ∈ Icc 0 (T b) →
      (∀ k ≤ n, amplitude x k = LayerScale.amplitude α b first g k) →
      (∀ k < n, 8 * H b (k+1) * globalBound b β (k+1) * width b first g (k+1) t ≤
        width b first g k t) →
      (∀ k ≤ i, ∀ y, radius y ≤ width b first g k t / 2 →
        strip ha hu.le B (T_pos b) n x k t y = 1) →
      (∀ k ≤ i, ∀ y, width b first g k t *
        ‖fderiv ℝ (strip ha hu.le B (T_pos b) n x k t) y‖ ≤
        A * (1 + radius y / width b first g k t)) →
      (∀ k < n, ∀ y, width b first g (k+1) t *
        ‖fderiv ℝ (strip ha hu.le B (T_pos b) n x (k+1) t) y‖ ≤ globalBound b β (k+1)) →
      ∀ k ≤ i, ∀ z, strip ha hu.le B (T_pos b) n x k t z ≠ 1 →
        ‖speed ha hu.le B (T_pos b) n x n t z‖ ≤ D * H b i * radius z := by
  obtain ⟨L,hL,hr⟩ := radial ha hu
  have hA' := zero_lt_one.trans_le hA
  have hv := velocityCost_pos ha
  refine ⟨8 * L * A + 2 * velocityCost α, by positivity, ?_⟩
  intro b c C first β t n i g W lo hi B x hb hf hβ hg hi' ht he hw hp hd hd' k hk z hn
  let d := fun j => width b first g j t
  let q := fun j => strip ha hu.le B (T_pos b) n x j t
  let V := fun j => amplitude x j • Synthesis.velocity α (q j) z
  have hδ (j) (hj : j ≤ n) : 0 < d j := hg.width hf hj ht
  have hrate (j) (hj : j ≤ n) : |amplitude x j| * (d j)^(-α) ≤ 4 * H b j := by
    rw [he j hj]
    exact amplitude_rate (zero_lt_one.trans ha) hu.le hf hg hj ht
  have hreg (j) : SmoothPeriodic (q j) := strip_regular ha hu.le B (T_pos b) n x j ht
  have hval (j) : ∀ y, q j y ∈ Icc 0 1 := strip_value ha hu.le B (T_pos b) n x j ht
  have hstep (j) (hj : j < n) : ‖V (j+1)‖ ≤ velocityCost α * (d j - d (j+1)) :=
    young_step ha hu (hδ _ hj) (one_le_H _ _) (one_le_globalBound hβ _ _)
      (hrate _ hj) (hw j hj) (hreg _) (hval _) (hd' j hj) z
  have htail := telescope hi' hstep
  have hdec : ∀ l ≤ n, k ≤ l → d l ≤ d k := by
    intro l hl hkl
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (shrink (hδ _ hl) (one_le_H _ _) (one_le_globalBound hβ _ _)
        (hw j hl)).trans (ih (by omega))
  have hz := radius_nonneg z
  have hnear : d k ≤ 2 * radius z := by
    have h : ¬radius z ≤ d k / 2 := fun h => hn (hp k hk z h)
    linarith only [h]
  have hsmall : d i - d n ≤ 2 * H b i * radius z := by
    refine (sub_le_self _ (hδ n le_rfl).le).trans
      ((hdec i hi' hk).trans (hnear.trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith only [one_le_H b i]) hz
  have hsum : ‖∑ j ∈ Finset.range (i+1), V j‖ ≤ (8*L*A)*H b i * radius z := by
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ j ∈ Finset.range (i+1),
      (L * A * radius z) * (4 * H b j)) (Finset.sum_le_sum ?_) ?_)
    · intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hjn := hj'.trans hi'
      have hvel := hr (hδ _ hjn) hA (hreg j) (hval j)
        (strip_even ha hu.le B (T_pos b) n x j ht) (hp j hj') (hd j hj') z
      unfold V
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hvel (abs_nonneg _)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrate j hjn) (by positivity : 0 ≤ L*A*radius z))
      exact le_of_eq (by ring)
    · rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (H_sum_le hb i)
        (by positivity : 0 ≤ (L*A*radius z)*4)).trans_eq (by ring)
  change ‖∑ j ∈ Finset.range (n+1), V j‖ ≤ _
  refine (norm_le_norm_sub_add _ (∑ j ∈ Finset.range (i+1), V j)).trans ?_
  exact (add_le_add (htail.trans (mul_le_mul_of_nonneg_left hsmall hv.le)) hsum).trans_eq (by ring)

/-- The estimate is valid for the clocked evolution itself, including
any physical prefix. The constant is independent of every scale
parameter and of the exponent in the global derivative bound. -/
theorem observed_time (ha : 1 < α) (hu : α < 2) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ C P β : ℝ, 0 ≤ β →
      ∀ᶠ b : ℝ in atTop, ∀ {c first S : ℝ} {n i : ℕ} {g : Lengths}
      {W : ℕ → Window} {lo hi : ℕ → ℝ} (B : ℝ) (x : Trials W lo hi),
      L b 0 ^ (-P) ≤ first → Growth b c C n g → i ≤ n → S ≤ T b →
      (∀ k ≤ n, amplitude x k = LayerScale.amplitude α b first g k) →
      (∀ k ≤ i, ∀ t ∈ Icc 0 S, ∀ y, radius y ≤ width b first g k t / 2 →
        strip ha hu.le B (T_pos b) n x k t y = 1) →
      (∀ k ≤ i, ∀ t ∈ Icc 0 S, ∀ y, width b first g k t *
        ‖fderiv ℝ (strip ha hu.le B (T_pos b) n x k t) y‖ ≤
        A * (1 + radius y / width b first g k t)) →
      (∀ k < n, ∀ t ∈ Icc 0 S, ∀ y, width b first g (k+1) t *
        ‖fderiv ℝ (strip ha hu.le B (T_pos b) n x (k+1) t) y‖ ≤ globalBound b β (k+1)) →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
        ‖matrix ha hu.le B (T_pos b) n x i t - matrix ha hu.le B (T_pos b) n x i s‖ ≤
          K * H b i ^ 2 * |t-s| := by
  obtain ⟨K,hK,hm⟩ := matrix_lipschitz ha hu
  obtain ⟨D,hD,hr⟩ := radial_sum ha hu hA
  refine ⟨8*K*D,by positivity,?_⟩
  intro C P β hβ
  filter_upwards [eventually_ge_atTop 1, separated C P β] with b hb hsep
  intro c first S n i g W lo hi B x hfirst hg hi' hS he hp hd hd' s hs t ht
  have hf := (Real.rpow_pos_of_pos (L_pos _ _) _).trans_le hfirst
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hS
  have hsum (r) (hr : r ∈ Icc 0 S) :
      ∑ k ∈ Finset.range (i+1), |amplitude x k| * width b first g k r ^ (-α) ≤ 8 * H b i := by
    refine le_trans ?_ (amplitude_sum (zero_lt_one.trans ha) hu.le hb hf hg hi' (hsub hr))
    refine Finset.sum_le_sum fun k hk => ?_
    rw [he k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hi')]
  have hv (k) (hk : k ≤ i) (r) (hr' : r ∈ Icc 0 S) (z)
      (hne : strip ha hu.le B (T_pos b) n x k r z ≠ 1) :
      ‖speed ha hu.le B (T_pos b) n x n r z‖ ≤ D * H b i * radius z :=
    hr B x hb hf hβ hg hi' (hsub hr') he (hsep hfirst hg (hsub hr'))
      (fun j hj => hp j hj r hr') (fun j hj => hd j hj r hr') (fun j hj => hd' j hj r hr')
      k hk z hne
  exact (hm B (T_pos b) n x i (width b first g) hS (mul_pos hD (H_pos _ _)).le
    (fun _ hk _ hr => hg.width hf (hk.trans hi') (hsub hr)) hp hsum hv s hs t ht).trans_eq
      (by ring)

end GsqgSingular.Causal.Observed
