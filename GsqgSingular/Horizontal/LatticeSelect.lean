/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeExpansion

@[expose] public section

/-!
# Passing selected outputs to the uncapped norm

At and below the cap, the uncapped analytic weight is paid for
exactly. The discarded modes are small in the ordinary total-order
norm, without a smallness claim in the original capped norm.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 680000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {d R B : ℝ}

/-- The selected modes need not form a subgroup, and need not contain
the zero mode. -/
def select (G : Grid) (K : ℝ≥0∞) (W : Weights T) (s : Set ℤ)
    (hs : ∀ j ∈ s, height K (G.freq j) = |G.freq j|) : Mask G K ∞ W W := by
  classical
  exact
    { scalar := fun j => if j ∈ s then 1 else 0
      cost := 1
      nonneg := zero_le_one
      scale := fun _ => le_rfl
      factor := by
        intro j t
        split
        next h => rw [norm_one, one_mul, one_mul, factor_eq, factor_eq, height_top, hs j h]
        next => rw [norm_zero, zero_mul, one_mul]; exact ((atFreq W K _).factor_pos _ _).le }

theorem select_coeff {s : Set ℤ} (hs : ∀ j ∈ s, height K (G.freq j) = |G.freq j|)
    (u : Space G K W E m) (j : ℤ) :
    coeff ((select G K W s hs).map E m u) j = s.indicator (coeff u) j := by
  rw [Mask.coefficient]
  by_cases hj : j ∈ s
  · simp [select, hj]
  · simp only [select, ite_eq_right hj, indicator_of_notMem hj]
    exact ContinuousMap.ext fun t => zero_smul ℂ (coeff u j t)

theorem select_contract {s : Set ℤ} (hs : ∀ j ∈ s, height K (G.freq j) = |G.freq j|)
    (u : Space G K W E m) : ‖(select G K W s hs).map E m u‖ ≤ ‖u‖ :=
  ((select G K W s hs).sum_bound u).trans_eq (one_mul _)

theorem below_cap (G : Grid) (hR : 0 ≤ R) :
    ∀ j ∈ {i : ℤ | i ≠ 0 ∧ |G.freq i| ≤ R},
      height (ENNReal.ofReal R) (G.freq j) = |G.freq j| := by
  intro j hj
  rw [height_finite hR, min_eq_left hj.2]

/-- Ordinary norm of the coefficient at horizontal scale ω, with the
time supremum inside the sum and no analytic factor. -/
def ordinary (W : Weights T) (k : ℝ) (v : C(T, Jet E m)) :=
  ⨆ t, A (W.ω t) k (v t)

def unweighted (W : Weights T) : Weights T where
  ω := W.ω
  ρ := 0
  w := 1
  ω_pos := W.ω_pos
  ρ_nonneg _ := le_rfl
  w_pos _ := zero_lt_one

theorem ordinary_eq (W : Weights T) (k : ℝ) (v : C(T, Jet E m)) :
    ordinary W k v = (unweighted W).envelope k v := by
  simp [ordinary, Weights.envelope_eq, unweighted]

theorem discard_one (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hρ : ∀ t, d ≤ W.ρ t) (hw : ∀ t, W.w t ≤ B) {k : ℝ} (hk : R < |k|)
    (v : C(T, Jet E m)) :
    ordinary W k v ≤ B * Real.exp (-(d*R)) * weight W (ENNReal.ofReal R) k v := by
  rw [ordinary_eq]
  have h := weight_nonneg W (ENNReal.ofReal R) k v
  refine (unweighted W).envelope_le _ _ (by positivity) fun t => ?_
  have hs := (atFreq W (ENNReal.ofReal R) k).le_envelope k v t
  rw [factor_eq, height_finite hR, min_eq_right hk.le] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ B * Real.exp (-(d*R))))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (A_nonneg (W.ω_pos t).le _ _)
  change Real.exp (0 * |k|) / 1 ≤ _
  rw [zero_mul, Real.exp_zero, div_one, ← mul_div_assoc, le_div_iff₀ (W.w_pos t), one_mul,
    mul_assoc, ← Real.exp_add]
  exact (hw t).trans (le_mul_of_one_le_right hB (Real.one_le_exp
    (by linarith [mul_le_mul_of_nonneg_right (hρ t) hR])))

/-- Discarding the projected tail. Its norm here has zero analytic
radius and no time allowance. The conclusion includes summability. -/
theorem discard (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hρ : ∀ t, d ≤ W.ρ t) (hw : ∀ t, W.w t ≤ B)
    (u : Space G (ENNReal.ofReal R) W E m) :
    let f := fun j : {j : ℤ // R < |G.freq j|} => ordinary W (G.freq j) (coeff u j)
    Summable f ∧ (∑' j, f j) ≤ B * Real.exp (-(d*R)) * ‖u‖ := by
  let C := B * Real.exp (-(d*R))
  have hc : 0 ≤ C := by unfold C; positivity
  let p := fun j : ℤ => R < |G.freq j|
  let g := fun j => C * weight W (ENNReal.ofReal R) (G.freq j) (coeff u j)
  have hg : HasSum g (C*‖u‖) := (hasSum_weight u).mul_left C
  intro f
  have hb (j : Subtype p) : f j ≤ g j := discard_one hR hB hρ hw j.property _
  have hp (j : Subtype p) : 0 ≤ f j := by
    unfold f
    rw [ordinary_eq]
    exact Weights.envelope_nonneg _ _ _
  have hs : Summable f := Summable.of_nonneg_of_le hp hb (hg.summable.subtype p)
  refine ⟨hs, ?_⟩
  change _ ≤ C*‖u‖
  rw [← hg.tsum_eq]
  exact hs.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ => mul_nonneg hc (weight_nonneg _ _ _ _)) hb hg.summable

/-- Uniform estimates over all positive finite caps determine an element
of the uncapped space. The continuous paths are prescribed in advance. -/
theorem uncap {u : ℤ → C(T, Jet E m)}
    (h : ∀ R : ℝ, 0 < R → ∃ z : Space G (ENNReal.ofReal R) W E m,
      coeff z = u ∧ ‖z‖ ≤ B) :
    ∃ z : Space G ∞ W E m, coeff z = u ∧ ‖z‖ ≤ B := by
  let f := fun j => weight W ∞ (G.freq j) (u j)
  have hf (s : Finset ℤ) : ∑ j ∈ s, f j ≤ B := by
    let R := 1 + ∑ j ∈ s, |G.freq j|
    have hr : 0 < R := by unfold R; positivity
    obtain ⟨z,hz,hb⟩ := h R hr
    have he : ∑ j ∈ s, f j =
        ∑ j ∈ s, weight W (ENNReal.ofReal R) (G.freq j) (coeff z j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : |G.freq j| ≤ R := (Finset.single_le_sum
        (fun i _ => abs_nonneg (G.freq i)) hj).trans (le_add_of_nonneg_left zero_le_one)
      unfold f
      rw [hz, weight_eq, weight_eq, height_top, height_finite hr.le, min_eq_left hle]
    rw [he]
    exact (sum_le_hasSum s (fun _ _ => weight_nonneg _ _ _ _) (hasSum_weight z)).trans hb
  have hs := summable_of_sum_le (fun _ => weight_nonneg _ _ _ _) hf
  have hu : Finite G ∞ W u := hs
  exact ⟨hu.toSpace,hu.coefficient,hu.norm.trans_le (hs.tsum_le_of_sum_le hf)⟩

end GsqgSingular.Horizontal.Capped
