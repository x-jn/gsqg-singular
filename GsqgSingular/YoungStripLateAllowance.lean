/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateSeries

@[expose] public section

/-!
# Exact change of positive time allowance for a compact exterior graph
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped

namespace Late

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {K : ℝ≥0∞} {W : Weights Y} {m : ℕ}
    {E : Set ℝ} [CompactSpace E] {ε : ℝ}

/-- Keep both spatial weights and set the time denominator to one. -/
def uniform (W : Weights Y) : Weights Y :=
  { W with w := 1, w_pos := fun _ => zero_lt_one }

def normalize (G : Grid) (K : ℝ≥0∞) (W : Weights Y) : Mask G K K W (uniform W) where
  scalar _ := 1
  cost := ‖W.w‖
  nonneg := norm_nonneg _
  scale _ := le_rfl
  factor j t := by
    rw [norm_one,one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (W.w.norm_coe_le_norm t)
      ((atFreq W K (G.freq j)).factor_pos _ _).le)
    rw [factor_eq,factor_eq,Real.norm_of_nonneg (W.w_pos t).le]
    change Real.exp _ / 1 ≤ W.w t * (Real.exp _ / W.w t)
    rw [div_one,mul_div_cancel₀ _ (W.w_pos t).ne']
    exact le_rfl

def restore (G : Grid) (K : ℝ≥0∞) (W : Weights Y) : Mask G K K (uniform W) W where
  scalar _ := 1
  cost := ‖reciprocal W.w W.w_pos‖
  nonneg := norm_nonneg _
  scale _ := le_rfl
  factor j t := by
    rw [norm_one,one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((reciprocal W.w W.w_pos).norm_coe_le_norm t)
      ((atFreq (uniform W) K (G.freq j)).factor_pos _ _).le)
    have he : reciprocal W.w W.w_pos t = (↑(W.w t):ℂ)⁻¹ := rfl
    rw [factor_eq,factor_eq,he,norm_inv,Complex.norm_real,Real.norm_of_nonneg (W.w_pos t).le]
    change Real.exp _ / W.w t ≤ (W.w t)⁻¹ * (Real.exp _ / 1)
    rw [div_one,div_eq_mul_inv,mul_comm]
    exact le_rfl

theorem normalize_coeff (u : Space G K W E m) (j : ℤ) :
    coeff ((normalize G K W).map E m u) j = coeff u j := by
  rw [Mask.coefficient]
  exact one_smul ℂ _

theorem restore_coeff (u : Space G K (uniform W) E m) (j : ℤ) :
    coeff ((restore G K W).map E m u) j = coeff u j := by
  rw [Mask.coefficient]
  exact one_smul ℂ _

theorem restore_normalize (u : Space G K W E m) :
    (restore G K W).map E m ((normalize G K W).map E m u) = u :=
  Capped.ext fun j => by rw [restore_coeff,normalize_coeff]

theorem normalize_restore (u : Space G K (uniform W) E m) :
    (normalize G K W).map E m ((restore G K W).map E m u) = u :=
  Capped.ext fun j => by rw [normalize_coeff,restore_coeff]

theorem restore_norm (u : Space G K (uniform W) E m) :
    ‖(restore G K W).map E m u‖ =
      ‖(clock G K (uniform W) E m (reciprocal W.w W.w_pos)).map u‖ := by
  rw [Capped.norm_eq,clock_norm]
  refine tsum_congr fun j => iSup_congr fun t => ?_
  rw [restore_coeff,show (uniform W).w t = 1 from rfl,one_mul]
  rfl

theorem restore_clock (σ : C(Y,ℂ)) (u : Space G K (uniform W) E m) :
    (clock G K W E m σ).map ((restore G K W).map E m u) =
      (restore G K W).map E m ((clock G K (uniform W) E m σ).map u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [clock_coeff,restore_coeff,restore_coeff,clock_coeff]


theorem normalize_atom (u : Space G K W (domain ε) m) (t : Y) (y : domain ε) (j : ℤ) :
    atom ((normalize G K W).map (domain ε) m u) t y j = atom u t y j := by
  rw [atom,atom,normalize_coeff]

theorem restore_atom (u : Space G K (uniform W) (domain ε) m) (t : Y) (y : domain ε) (j : ℤ) :
    atom ((restore G K W).map (domain ε) m u) t y j = atom u t y j := by
  rw [atom,atom,restore_coeff]

theorem normalize_eval (u : Space G K W (domain ε) m) (x : ℝ) (t : Y) (y : domain ε) :
    eval G K (uniform W) m x t y ((normalize G K W).map (domain ε) m u) =
      eval G K W m x t y u := by
  rw [← (eval_hasSum ((normalize G K W).map (domain ε) m u) t y x).tsum_eq,
    ← (eval_hasSum u t y x).tsum_eq]
  exact tsum_congr fun j => by rw [normalize_atom]

theorem restore_eval (u : Space G K (uniform W) (domain ε) m) (x : ℝ) (t : Y) (y : domain ε) :
    eval G K W m x t y ((restore G K W).map (domain ε) m u) =
      eval G K (uniform W) m x t y u := by
  rw [← normalize_eval,normalize_restore]

theorem restore_clock_norm (σ : C(Y,ℂ)) (u : Space G K (uniform W) E m) :
    ‖(clock G K W E m σ).map ((restore G K W).map E m u)‖ =
      ‖(clock G K (uniform W) E m (reciprocal W.w W.w_pos * σ)).map u‖ := by
  rw [restore_clock,restore_norm,clock_mul]

theorem normalize_bound {a : ℝ} (ha : 0 ≤ a) (h : ∀ t, W.w t ≤ a)
    (u : Space G K W E m) :
    ‖(normalize G K W).map E m u‖ ≤ a * ‖u‖ := by
  have hw : ‖W.w‖ ≤ a := (ContinuousMap.norm_le _ ha).mpr fun t =>
    (Real.norm_of_nonneg (W.w_pos t).le).le.trans (h t)
  exact ((normalize G K W).sum_bound u).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

theorem restore_bound {b : ℝ} (hb : 0 < b) (h : ∀ t, b ≤ W.w t)
    (u : Space G K (uniform W) E m) :
    ‖(restore G K W).map E m u‖ ≤ b⁻¹ * ‖u‖ := by
  have hw : ‖reciprocal W.w W.w_pos‖ ≤ b⁻¹ := by
    refine (ContinuousMap.norm_le _ (inv_nonneg.mpr hb.le)).mpr fun t => ?_
    have he : reciprocal W.w W.w_pos t = (↑(W.w t):ℂ)⁻¹ := rfl
    rw [he,norm_inv,Complex.norm_real,Real.norm_of_nonneg (W.w_pos t).le]
    exact inv_anti₀ hb (h t)
  exact ((restore G K W).sum_bound u).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

end Late
end GsqgSingular.YoungStrip

