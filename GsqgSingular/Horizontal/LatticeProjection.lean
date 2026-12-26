/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeLift
public import GsqgSingular.Horizontal.LatticeInput

@[expose] public section

/-!
# Output projections, changes of radius and exponential tails

The projection acts on the completed output. Only the output frequency
is selected, so all tuples yielding it are retained. Exponential gain on
a high-frequency tail saturates at the cap.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K J : ℝ≥0∞} {U W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- A scalar multiplier with its precise loss or gain of weight. -/
structure Mask (G : Grid) (J K : ℝ≥0∞) (U W : Weights T) where
  scalar : ℤ → ℂ
  cost : ℝ
  nonneg : 0 ≤ cost
  scale : ∀ t, W.ω t ≤ U.ω t
  factor : ∀ j t, ‖scalar j‖ * (atFreq W K (G.freq j)).factor (G.freq j) t ≤
    cost * (atFreq U J (G.freq j)).factor (G.freq j) t

namespace Mask
variable (M : Mask G J K U W)

theorem weight_bound (j : ℤ) (v : C(T, Jet E m)) :
    weight W K (G.freq j) (M.scalar j • v) ≤ M.cost * weight U J (G.freq j) v := by
  refine Weights.envelope_le _ _ _ (mul_nonneg M.nonneg (weight_nonneg _ _ _ _)) fun t => ?_
  change _ * A (W.ω t) (G.freq j) (M.scalar j • v t) ≤ _
  rw [A_smul, ← mul_assoc, mul_comm _ ‖M.scalar j‖]
  refine (mul_le_mul (M.factor j t) (A_mono (W.ω_pos t).le (M.scale t) _ _)
    (A_nonneg (W.ω_pos t).le _ _)
    (mul_nonneg M.nonneg ((atFreq U J _).factor_pos _ _).le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((atFreq U J _).le_envelope _ _ _) M.nonneg

def transform (E : Set ℝ) [CompactSpace E] (m : ℕ) : Transform G J K U W E m m where
  symbol j := LinearMap.lsmul ℂ _ (M.scalar j)
  cost := M.cost
  nonneg := M.nonneg
  bound j v := M.weight_bound j v

def map (E : Set ℝ) [CompactSpace E] (m : ℕ) : Space G J U E m →L[ℂ] Space G K W E m :=
  (M.transform E m).map

theorem sum_bound (u : Space G J U E m) : ‖M.map E m u‖ ≤ M.cost * ‖u‖ :=
  (M.transform E m).bound_apply u

theorem norm_map (E : Set ℝ) [CompactSpace E] (m : ℕ) : ‖M.map E m‖ ≤ M.cost :=
  (M.transform E m).norm_map

theorem coefficient (u : Space G J U E m) (j : ℤ) :
    coeff (M.map E m u) j = M.scalar j • coeff u j :=
  (M.transform E m).coefficient u j

end Mask

/-- Projection of the final modes onto an arbitrary subset. -/
def project (G : Grid) (K : ℝ≥0∞) (W : Weights T) (s : Set ℤ) : Mask G K K W W := by
  classical
  exact
    { scalar := fun j => if j ∈ s then 1 else 0
      cost := 1
      nonneg := zero_le_one
      scale := fun _ => le_rfl
      factor := by
        intro j t
        have hp := (atFreq W K (G.freq j)).factor_pos (G.freq j) t
        split <;> simp [hp.le] }

theorem project_coeff (s : Set ℤ) (u : Space G K W E m) (j : ℤ) :
    coeff ((project G K W s).map E m u) j = s.indicator (coeff u) j := by
  rw [Mask.coefficient]
  by_cases h : j ∈ s
  · simp [project, h]
  · simp only [project, ite_eq_right h, Set.indicator_of_notMem h]
    exact ContinuousMap.ext fun t => zero_smul ℂ (coeff u j t)

theorem project_contract (s : Set ℤ) (u : Space G K W E m) :
    ‖(project G K W s).map E m u‖ ≤ ‖u‖ :=
  ((project G K W s).sum_bound u).trans_eq (one_mul _)

def restrict (G : Grid) (hK : K ≤ J) (hω : ∀ t, W.ω t ≤ U.ω t)
    (hρ : ∀ t, W.ρ t ≤ U.ρ t) (hw : ∀ t, U.w t ≤ W.w t) : Mask G J K U W where
  scalar _ := 1
  cost := 1
  nonneg := zero_le_one
  scale := hω
  factor j t := by
    rw [norm_one, one_mul, one_mul, factor_eq, factor_eq]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_monotone
      (mul_le_mul (hρ t) (height_mono hK _) (height_nonneg _ _) (U.ρ_nonneg _))) (U.w_pos _) (hw _)

theorem height_abs_mono (K : ℝ≥0∞) {k l : ℝ} (h : |k| ≤ |l|) : height K k ≤ height K l := by
  unfold height
  split
  · exact h
  · exact min_le_min h le_rfl

/-- A true tail estimate with a radius gap and unchanged polynomial orders. -/
def high (G : Grid) (K : ℝ≥0∞) {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hω : ∀ t, W.ω t ≤ U.ω t) (hρ : ∀ t, W.ρ t + d ≤ U.ρ t)
    (hw : ∀ t, U.w t ≤ W.w t) : Mask G K K U W where
  scalar j := if R ≤ |G.freq j| then 1 else 0
  cost := Real.exp (-(d * height K R))
  nonneg := (Real.exp_pos _).le
  scale := hω
  factor j t := by
    split
    next hj =>
      rw [norm_one, one_mul, factor_eq, factor_eq, ← mul_div_assoc, ← Real.exp_add]
      refine div_le_div₀ (Real.exp_pos _).le (Real.exp_monotone ?_) (U.w_pos _) (hw _)
      have hh := mul_le_mul_of_nonneg_left (height_abs_mono K
        (show |R| ≤ |G.freq j| by rwa [abs_of_nonneg hR])) hd
      have he := mul_le_mul_of_nonneg_right (hρ t) (height_nonneg K (G.freq j))
      rw [add_mul] at he
      linarith
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le ((atFreq U K _).factor_pos _ _).le

end GsqgSingular.Horizontal.Capped
