module

public import GsqgSingular.HyperplaneSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# The large powers of Q in `ev:select`

These inequalities keep the constants multiplying the late source
independent of L. Only the early charge and the junction error receive
a polynomial loss in Q.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Filter Set

def scaleQ (L : ℝ) := Real.exp (Real.log L ^ 2)

def scaleMu (L : ℝ) := (L ^ 40)⁻¹

variable {a e t b L μ Q k C D M G V : ℝ} {n m : ℕ}

theorem scaleQ_pos (L : ℝ) : 0 < scaleQ L := Real.exp_pos _

theorem scaleQ_large (n : ℕ) : ∀ᶠ L : ℝ in atTop, L ^ n ≤ scaleQ L := by
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (n:ℝ)]
    with L hL h
  have hpos := zero_lt_one.trans_le hL
  rw [← Real.log_le_log_iff (pow_pos hpos _) (scaleQ_pos L),
    Real.log_pow,scaleQ,Real.log_exp,sq]
  exact mul_le_mul_of_nonneg_right h (Real.log_nonneg hL)

theorem cost_le (hL : 1 ≤ L) (hμ : μ ∈ Ioc (0:ℝ) 1) (k : ℝ) :
    cost L μ k ≤ (L / μ) ^ 2 := by
  have hl := zero_lt_one.trans_le hL
  have hm := hμ.1
  have h₁ := (one_le_div hμ.1).mpr (hμ.2.trans hL)
  have hs : μ ≤ Real.sqrt μ := Real.le_sqrt_of_sq_le
    (by rw [sq]; exact mul_le_of_le_one_right hm.le hμ.2)
  unfold cost
  split_ifs
  · exact le_rfl
  · rw [sq, div_eq_mul_one_div (L / μ)]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hl.le hL hμ.1 hs) (by positivity)
  · exact le_self_pow₀ h₁ (by norm_num)

theorem cost_scale (hL : 1 ≤ L) (k : ℝ) : cost L (scaleMu L) k ≤ L ^ 82 := by
  have hμ : scaleMu L ∈ Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (pow_pos (zero_lt_one.trans_le hL) _),
      inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  refine (cost_le hL hμ k).trans_eq ?_
  rw [scaleMu,div_inv_eq_mul,← pow_succ',← pow_mul]

/-- The contraction inequality is automatic for all sufficiently large L,
simultaneously for all harmonics. -/
theorem cost_small (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ k, C * cost L (scaleMu L) k * (D * (Real.sqrt (scaleQ L))⁻¹) ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*C*D), scaleQ_large 166]
    with L hL hcd hQ
  intro k
  have hL₀ := zero_lt_one.trans_le hL
  have h : L * L^82 ≤ Real.sqrt (scaleQ L) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_succ', ← pow_mul]
    exact hQ
  have hs := (mul_le_mul hcd (cost_scale hL k)
    (cost_pos hL₀ (inv_pos.mpr (pow_pos hL₀ 40)) k).le hL₀.le).trans h
  have hq := Real.sqrt_pos.mpr (scaleQ_pos L)
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hq]
  linarith only [hs]

private structure PowerBound (Q : ℝ) (n : ℕ) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ Q ^ n

private theorem PowerBound.first (hc : 0 ≤ C) (h : C ≤ Q) : PowerBound Q 1 C :=
  ⟨hc,by simpa using h⟩

private theorem PowerBound.mul (hc : PowerBound Q n C) (hd : PowerBound Q m D) :
    PowerBound Q (n+m) (C * D) := by
  refine ⟨mul_nonneg hc.nonneg hd.nonneg,?_⟩
  rw [pow_add]
  exact mul_le_mul hc.bound hd.bound hd.nonneg (hc.nonneg.trans hc.bound)

private theorem PowerBound.add (hc : PowerBound Q n C) (hd : PowerBound Q m D)
    (hq : 2 ≤ Q) : PowerBound Q (n+m+1) (C + D) := by
  have h₁ : 1 ≤ Q := by linarith
  have h₂ := hc.bound.trans (pow_le_pow_right₀ h₁ (Nat.le_add_right n m))
  have h₃ := hd.bound.trans (pow_le_pow_right₀ h₁ (Nat.le_add_left m n))
  refine ⟨add_nonneg hc.nonneg hd.nonneg,?_⟩
  rw [pow_succ]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hq (hc.nonneg.trans h₂)]

private theorem PowerBound.sqrt (hc : PowerBound Q n C) (hq : 1 ≤ Q) :
    PowerBound Q n (Real.sqrt C) := by
  refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hc.bound).trans ?_⟩
  exact Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ hq))

theorem transfer_power (hQ : 6 ≤ Q) (hM : M ∈ Icc (0:ℝ) Q)
    (hG : G ∈ Icc (0:ℝ) Q) (hC : C ∈ Icc (0:ℝ) Q) (hV : V ∈ Icc (0:ℝ) Q)
    (he : e ∈ Icc a t) (hT : t - a ≤ Q ^ 2) (n : ℕ) :
    transfer ((Q ^ 3)⁻¹ / 2) ((1 + 4 * Q ^ n) * (M + 5 / 4 * Q ^ n))
      a e t (2 * C * V) G ≤ Q ^ (30 * n + 200) := by
  have h₁ : 1 ≤ Q := by linarith
  have h₂ : 2 ≤ Q := by linarith
  have h₀ := zero_le_one.trans h₁
  have hone := PowerBound.first zero_le_one h₁
  have htwo := PowerBound.first zero_le_two h₂
  have hfour := PowerBound.first (by norm_num : (0:ℝ) ≤ 4) (show 4 ≤ Q by linarith)
  have hfrac := PowerBound.first (by norm_num : (0:ℝ) ≤ 5/4) (show 5/4 ≤ Q by linarith)
  have hsix := PowerBound.first (by norm_num : (0:ℝ) ≤ 6) hQ
  have hp (i : ℕ) : PowerBound Q i (Q^i) := ⟨pow_nonneg h₀ i,le_rfl⟩
  have hN := (hone.add (hfour.mul (hp n)) h₂).mul
    ((PowerBound.first hM.1 hM.2).add (hfrac.mul (hp n)) h₂)
  have hR := hone.add ((hfour.mul (hN.mul hN)).mul (hp 3)) h₂
  have hs := hR.sqrt h₁
  have hB := (hsix.mul hR).mul hs
  have hI : PowerBound Q 2 (e-a) := ⟨sub_nonneg.mpr he.1,
    (sub_le_sub_right he.2 a).trans hT⟩
  have hJ : PowerBound Q 2 (t-e) := ⟨sub_nonneg.mpr he.2,(sub_le_sub_left he.1 t).trans hT⟩
  have hv := (htwo.mul (PowerBound.first hC.1 hC.2)).mul (PowerBound.first hV.1 hV.2)
  have hw := htwo.mul ((PowerBound.first hG.1 hG.2).mul (hone.add hJ h₂))
  have hstart := hB.mul (hv.add hI h₂)
  have h := (hstart.add (hs.mul (hstart.add hv h₂)) h₂).add (hw.mul hstart) h₂
  have hf (N : ℝ) : factor ((Q ^ 3)⁻¹ / 2) N = 1 + 4 * (N * N) * Q ^ 3 := by
    rw [factor, div_div_eq_mul_div, div_inv_eq_mul]
    ring
  rw [transfer, startFactor, hf]
  exact h.bound.trans (pow_le_pow_right₀ h₁ (by omega))

theorem scaleQ_tendsto : Tendsto scaleQ atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro c
  filter_upwards [eventually_ge_atTop c,scaleQ_large 1] with L hL h
  exact le_trans (show c ≤ L ^ 1 by simpa using hL) h

theorem scaleMu_small : Tendsto scaleMu atTop (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (tendsto_pow_atTop (by norm_num : 40 ≠ 0)).inv_tendsto_atTop
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact inv_pos.mpr (pow_pos hL _)

end GsqgSingular.Hyperplane
