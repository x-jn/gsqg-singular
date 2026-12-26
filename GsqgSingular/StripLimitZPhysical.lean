/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitZOrder
public import GsqgSingular.StripLimitEndpoint
public import Mathlib.Topology.Algebra.Group.Order

@[expose] public section

/-!
# Orders in physical time and divergence of the velocity derivative

The observation is minus curl at the fixed spatial origin, on the
unmodified maximal solution for every time strictly before its lifespan.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open Terminal Scales

variable {α S : ℝ} {χ : Path} {v : Velocity} {f : Field}

private theorem map_remaining (S : ℝ) :
    map (fun t => S-t) (𝓝[<] S) = 𝓝[>] (0:ℝ) := by
  have h : map (Neg.neg : ℝ → ℝ) (𝓝[<] S) = 𝓝[>] (-S) := Filter.neg_nhdsLT
  rw [show (fun t => S - t) = (S + ·) ∘ Neg.neg by funext t; simp [sub_eq_add_neg],
    ← map_map, h, map_add_left_nhdsGT, add_neg_cancel]

def curlRatio (S : ℝ) (v : Velocity) (t : ℝ) :=
  Real.log (rotation (v t) 0) / Real.log (S - t)⁻¹

def PhysicalOrders (S : ℝ) (v : Velocity) : Prop :=
  Tendsto (fun t => (S-t) * rotation (v t) 0) (𝓝[<] S) atTop ∧
  liminf (curlRatio S v) (𝓝[<] S) = 1 ∧
  limsup (curlRatio S v) (𝓝[<] S) = 25/16 ∧
  Tendsto (fun t => (S-t) * ‖fderiv ℝ (v t) 0‖) (𝓝[<] S) atTop ∧
  Tendsto (fun t => ‖fderiv ℝ (v t) 0‖) (𝓝[<] S) atTop

theorem Orders.physical (ho : Orders α S χ)
    (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hs : ∀ s : ℝ, 0 < s → s < S → Solves α f s χ v) : PhysicalOrders S v := by
  have hreg := regular_near_end hS hs
  have heq : ∀ᶠ t in 𝓝[<] S, Z α (χ t) = rotation (v t) 0 :=
    hreg.mono fun _ h => Z_eq_rotation ha hu h.1 h.2.1.continuous h.2.2.2
  have ht : Tendsto (fun t => S - t) (𝓝[<] S) (𝓝[>] (0:ℝ)) := (map_remaining S).le
  have h₁ : Tendsto (fun t => (S-t) * rotation (v t) 0) (𝓝[<] S) atTop := by
    refine (ho.1.comp ht).congr' ?_
    filter_upwards [heq] with t h
    simp only [Function.comp_apply, observation, sub_sub_cancel, h]
  have h₂ : curlRatio S v =ᶠ[𝓝[<] S] orderRatio (observation α S χ) ∘ (fun t => S-t) := by
    filter_upwards [heq] with t h
    simp only [Function.comp_apply, curlRatio, orderRatio, observation, sub_sub_cancel, h]
  have h₃ : Tendsto (fun t => (S-t) * ‖fderiv ℝ (v t) 0‖) (𝓝[<] S) atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [h₁.eventually_ge_atTop (2*K), hreg, heq, Ioo_mem_nhdsLT hS]
      with t h h' h'' ht'
    have hu' := abs_Z_le_fderiv ha hu h'.1 h'.2.1.continuous h'.2.2.2
    have hb : rotation (v t) 0 ≤ 2 * ‖fderiv ℝ (v t) 0‖ :=
      h''.symm.trans_le ((le_abs_self _).trans hu')
    have hle := h.trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht'.2.le))
    linarith only [hle]
  refine ⟨h₁, ?_, ?_, h₃, ?_⟩
  · rw [liminf_congr h₂, liminf_comp, map_remaining]
    exact ho.2.1
  · rw [limsup_congr h₂, limsup_comp, map_remaining]
    exact ho.2.2
  · refine tendsto_atTop.2 fun K => ?_
    filter_upwards [h₃.eventually_ge_atTop K, Ioo_mem_nhdsLT (sub_lt_self S one_pos)] with t h ht'
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht'.1]))

end GsqgSingular.StripLimit
