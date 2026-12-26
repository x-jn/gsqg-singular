/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TimeChange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The first-strip clock and periodic error sizes

The first clock is a translation. The numerical estimates below use the
period actually seen by the graph, including the factor 2π. The jet cost
A can be fixed at any nonnegative value before taking L large.
-/

noncomputable section
namespace GsqgSingular.FirstScale

open Real Filter Set GsqgSingular.TimeChange
open scoped Topology

theorem unit_clock (T t : ℝ) : clock T (fun _ => 1) t = t - T := by
  simp [clock]

theorem unit_change {T : ℝ} (hT : 0 ≤ T) : Change 0 T (fun _ => 1) :=
  change ⟨le_rfl,hT⟩ continuousOn_const (fun _ _ => zero_lt_one)

theorem unit_span (T : ℝ) : span 0 T (fun _ => 1) = Icc (-T) 0 := by
  simp [span,unit_clock]

theorem unit_inverse {T s : ℝ} (hs : s ∈ Icc (-T) 0) :
    physical 0 T (fun _ => 1) s = s + T := by
  have hT : 0 ≤ T := by linarith [hs.1,hs.2]
  have hm : s ∈ span 0 T (fun _ => 1) := by rw [unit_span]; exact hs
  have h := (unit_change hT).right hm
  rw [unit_clock] at h
  exact sub_eq_iff_eq_add.mp h

/-- Constants for the finite product in Section 6. The extra factor
two in the amplitude reserve is kept here. -/
theorem closure_choices {α cH C : ℝ} (ha : 0 < α) (hcH : 0 < cH) (hC : 0 < C) :
    let τ := min (1 / 2) (1 / (4 * C))
    let ca := α * cH / 2
    let c₁ := min 1 (ca / 4)
    let c₀ := c₁ / 16
    τ ∈ Ioc (0 : ℝ) (1 / 2) ∧ τ * (4 * C) ≤ 1 ∧
      c₁ ∈ Ioc (0 : ℝ) 1 ∧ 4*c₁ ≤ ca ∧ c₀ ∈ Ioc (0 : ℝ) 1 := by
  intro τ ca c₁ c₀
  have hτ : τ ≤ 1 / (4 * C) := min_le_right _ _
  have h₁ : c₁ ≤ 1 := min_le_left _ _
  have hp : 0 < c₁ := lt_min zero_lt_one (by unfold ca; positivity)
  exact ⟨⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩,
    (le_div_iff₀ (by positivity)).mp hτ,⟨hp,h₁⟩,
    by linarith [show c₁ ≤ ca / 4 from min_le_right _ _],
    ⟨by unfold c₀; positivity,by unfold c₀; linarith⟩⟩

/-- The first frequency count has precisely the required power at
jet order five. -/
theorem count_ge {α : ℝ} (ha : 1 < α) (L : ℝ) :
    L ^ ((3 * periodLoss α + 500) / (α - 1)) ≤ (waveCount α L : ℝ) := by
  unfold waveCount waveExponent
  rw [ite_eq_left ha]
  exact Nat.le_ceil _

/-- Uniform reciprocal-period estimate, also valid for finer lattices. -/
theorem inverse_period {q f hi L K : ℝ} {N : ℕ} (hq : 0 < q) (hf : 0 < f)
    (hu : f ≤ hi) (hL : 0 < L) (hN : L ^ (K/q) ≤ (N : ℝ)) :
    let P := 2*π / (f / (N : ℝ))
    0 < P ∧ P ^ (-q) ≤ (hi / (2*π)) ^ q / L ^ K := by
  intro P
  have hn := (Real.rpow_pos_of_pos hL _).trans_le hN
  have hP : 0 < P := by unfold P; positivity
  have hhi := hf.trans_le hu
  have hNp := Real.rpow_le_rpow (Real.rpow_pos_of_pos hL _).le hN hq.le
  rw [← Real.rpow_mul hL.le,div_mul_cancel₀ _ hq.ne'] at hNp
  have hid : P⁻¹ = (f / (2*π)) / (N:ℝ) := by
    unfold P
    field_simp
  refine ⟨hP,?_⟩
  rw [Real.rpow_neg hP.le,← Real.inv_rpow hP.le,hid,Real.div_rpow (by positivity) hn.le]
  exact div_le_div₀ (by positivity)
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hu (by positivity)) hq.le)
    (Real.rpow_pos_of_pos hL _) hNp

/-- The polynomial loss at the first periodic strip. Here A is
40 d₀ (M+1), with M arbitrary. The first estimate maps the zero
correction into the smaller ball. The other two numerical factors are
both at most L⁻⁷¹. These are inequalities for the indicated factors
before any application to estimates of the nonlinear operators. -/
theorem period_budget {q A hi c C : ℝ} (hq : 0 < q) (hA : 0 ≤ A)
    (hhi : 0 < hi) (hc : 0 < c) (hC : 0 < C) :
    let B := 10 * (A + 100)
    ∀ᶠ L : ℝ in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      ∀ N : ℕ, L ^ ((3*B+500)/q) ≤ (N:ℝ) →
        let P := 2*π / (f / (N:ℝ))
        let r₀ := L ^ (-78:ℝ)
        let e := exp (-c * L / 2)
        0 < P ∧ 0 < r₀ ∧
        C * (r₀⁻¹)^2 * (P ^ (-q) * r₀ + e) ≤ L ^ (-B-1) ∧
        C * L ^ (2*A-B) ≤ L ^ (-71:ℝ) ∧
        C * r₀⁻¹ * L ^ A * (P ^ (-q) + e) ≤ L ^ (-71:ℝ) := by
  intro B
  let K := 3 * B + 500
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K (c/2) (by positivity)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop ((hi / (2*π))^q + 1), he]
    with L hcl hhl he
  intro f hf hu N hn P r₀ e
  have hL := hC.trans_le hcl
  have hl : 1 ≤ L := (le_add_of_nonneg_left
    (Real.rpow_pos_of_pos (div_pos hhi (by positivity : 0 < 2*π)) q).le).trans hhl
  obtain ⟨hP,hp⟩ := inverse_period (K := K) hq hf hu hL hn
  have hr : 0 < r₀ := Real.rpow_pos_of_pos hL _
  have hru : r₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  have hri : r₀⁻¹ = L ^ (78:ℝ) := by unfold r₀; rw [Real.rpow_neg hL.le,inv_inv]
  have hrs : (r₀⁻¹)^2 = L ^ (156:ℝ) := by
    rw [hri, ← Real.rpow_two, ← Real.rpow_mul hL.le]
    norm_num
  have hep : 0 < e := exp_pos _
  have hel : e ≤ 1 / L^K := by
    rw [le_div_iff₀' (by positivity),show e = exp (-(c/2)*L) by unfold e; congr 1; ring]
    exact he
  have hpe : P ^ (-q) + e ≤ L ^ (1-K) := by
    refine (add_le_add hp hel).trans ?_
    rw [← add_div,Real.rpow_sub hL,Real.rpow_one]
    exact div_le_div_of_nonneg_right hhl (by positivity)
  have hpe' : P ^ (-q) * r₀ + e ≤ L ^ (1-K) :=
    (add_le_add (mul_le_of_le_one_right (by positivity) hru) le_rfl).trans hpe
  refine ⟨hP,hr,?_,?_,?_⟩
  · rw [hrs]
    calc
      _ ≤ L * L ^ (156:ℝ) * L ^ (1-K) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcl (by positivity)) hpe' (by positivity)
          (by positivity)
      _ = L ^ (1 + 156 + (1-K)) := by rw [Real.rpow_add hL,Real.rpow_add hL,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by unfold K B; linarith)
  · calc
      _ ≤ L * L ^ (2*A-B) := mul_le_mul_of_nonneg_right hcl (by positivity)
      _ = L ^ (1 + (2*A-B)) := by rw [Real.rpow_add hL,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by unfold B; linarith)
  · rw [hri]
    calc
      _ ≤ L * L ^ (78:ℝ) * L ^ A * L ^ (1-K) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcl
          (by positivity)) (by positivity)) hpe (by positivity) (by positivity)
      _ = L ^ (1 + 78 + A + (1-K)) := by
        rw [Real.rpow_add hL,Real.rpow_add hL,Real.rpow_add hL,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by unfold K B; linarith)

/-- The parameters used by the actual first strip correspond to M=5. -/
theorem first_budget {α hi c C : ℝ} (ha : 1 < α) (hhi : 0 < hi)
    (hc : 0 < c) (hC : 0 < C) :
    let A := 40 * (lossOrder α : ℝ) * (5+1)
    let B := periodLoss α
    ∀ᶠ L : ℝ in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      let P := 2*π / (f / (waveCount α L : ℝ))
      let r₀ := L ^ (-78:ℝ)
      let e := exp (-c * L / 2)
      0 < P ∧ 0 < r₀ ∧
      C * (r₀⁻¹)^2 * (P ^ (-(α-1)) * r₀ + e) ≤ L ^ (-B-1) ∧
      C * L ^ (2*A-B) ≤ L ^ (-71:ℝ) ∧
      C * r₀⁻¹ * L ^ A * (P ^ (-(α-1)) + e) ≤ L ^ (-71:ℝ) := by
  intro A B
  have hA : 0 ≤ A := by unfold A; positivity
  have hb := period_budget (sub_pos.mpr ha) hA hhi hc hC
  filter_upwards [hb] with L h
  intro f hf hu
  exact h f hf hu (waveCount α L) (count_ge ha L)

end GsqgSingular.FirstScale
