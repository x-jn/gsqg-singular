/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceField
public import GsqgSingular.StripTimes

@[expose] public section

/-!
# Physical initial data from the two first harmonics

The order chosen for the initial trace can exceed the working order
of the iteration. The exponent absorbs constants at fixed order,
independently of the number of remaining contributions.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open GraphLevel GraphLevel.ErrorMode


open Filter StripTimes

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {W : Weights T} {G : Grid} {K : ℝ≥0∞} {ε A B l r : ℝ} {m n d : ℕ}
    {f : Field}

theorem absorb_constant {C : ℝ} (hc : C ≤ q l)
    (ha : (d:ℝ)+1 ≤ A) (hr : 0 ≤ r) :
    C * (q l^d * r) ≤ q l ^ A * r := by
  have hq := q_pos l
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  calc
    _ ≤ q l * q l^d := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = q l^((d:ℝ)+1) := by rw [Real.rpow_add hq,Real.rpow_natCast,Real.rpow_one,mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (q_ge_one l) ha

theorem absorb_unit {C : ℝ} (hc : C ≤ q l) (hC : 0 ≤ C)
    (ha : ((d+n:ℕ):ℝ) ≤ A) (hr : 0 ≤ r) :
    C^n * (q l^d * r) ≤ q l ^ A * r := by
  have hq := q_pos l
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  calc
    _ ≤ q l^n * q l^d := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC hc _) (by positivity)
    _ = q l^((d+n:ℕ):ℝ) := by rw [Real.rpow_natCast,pow_add,mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (q_ge_one l) ha

theorem harmonic_weight {g : ℤ → Jet (domain ε) n} (hs : Summable (fun j => ‖g j‖))
    (hg : ∑' j, ‖g j‖ ≤ B) (hu : ∀ j, |G.freq j| ≠ 1 → g j = 0) :
    Summable (Time.startWeight G.N n g) ∧ ∑' j, Time.startWeight G.N n g j ≤ 2^n * B := by
  have h (j : ℤ) : Time.startWeight G.N n g j = 2^n * ‖g j‖ := by
    change (1+|G.freq j|)^n * ‖g j‖ = _
    by_cases hj : |G.freq j| = 1
    · rw [hj,one_add_one_eq_two]
    rw [hu j hj,norm_zero,mul_zero,mul_zero]
  rw [funext h]
  refine ⟨hs.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem seed_bound {X : Space G K W (domain ε) m} {t : T}
    (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hu : ∀ z : Point, z.2 ∈ domain ε →
      (value 0 (synth G K W (domain ε) m z.1 t X) z.2).re = f z)
    {g v : ℤ → Jet (domain ε) n}
    (hg : ∀ j (y : domain ε), value 0 (g j) y = value 0 (coeff X j t) y)
    (hl : ∀ j, |G.freq j| ≠ 1 → g j = 0)
    (hs : Summable (fun j => ‖v j‖ + ‖g j‖))
    (hb : ∑' j, (‖v j‖ + ‖g j‖) ≤ B) :
    Estimates.Bounded (Estimates.domain ε) n (8^n * B) f := by
  have h (j : ℤ) : ‖g j‖ ≤ ‖v j‖ + ‖g j‖ :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  obtain ⟨h₁,h₂⟩ := harmonic_weight hs' ((hs'.tsum_le_tsum h hs).trans hb) hl
  refine (raised_bound (X := X) (t := t) hε hε' hu hg h₁ h₂).enlarge ?_
  rw [← mul_assoc,← mul_pow]
  norm_num

def orderCost (d n : ℕ) : ℝ := ((d+(n+2):ℕ):ℝ)

theorem orderCost_pos (d n : ℕ) : 0 < orderCost d n := by
  unfold orderCost
  positivity

theorem seed_cost (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, (8:ℝ)^n ≤ q l := tendsto_q.eventually_ge_atTop _

end GsqgSingular.LateProfile.Initial
