/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphLinear

@[expose] public section

/-!
# Summing an initial trace, at all fixed derivative orders

An estimate by the norm of the weighted Hilbert embedding suffices
for each selected initial coefficient. The same numerical constant
applies to differences as long as the selected response is additive.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000
open Set
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights Propagator WeightedStep
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet E M →L[ℝ] H) {C B : ℝ}

def start : p.I := ⟨-p.T,left_mem_Icc.mpr (neg_nonpos.mpr p.duration.le)⟩

theorem mode_start (u : p.Path G E M) (i : ℤ) :
    p.mode u i p.start = p.raw u i ⟨0,left_mem_Icc.mpr p.duration.le⟩ := by
  have h : p.clock p.start = ⟨0,left_mem_Icc.mpr p.duration.le⟩ :=
    Subtype.ext (neg_add_cancel _)
  rw [mode,p.rebase_apply,h]

theorem energy_start (k : ℝ) (f : C(p.I,Jet E M)) :
    Real.sqrt 2 * ‖ι (f p.start)‖ ≤ p.r * p.energy ι k f := by
  refine le_trans ?_ (p.energy_lower ι k f p.start)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hρ : 0 ≤ p.ρ p.start :=
    (div_nonneg p.freq.le (by norm_num)).trans (p.radius p.start).1
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ (abs_nonneg k)))
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))

def traceCost (n : ℕ) (B : ℝ) := (9/2)^n * (B*p.r) * p.L^5

theorem traceCost_nonneg (n : ℕ) (hB : 0 ≤ B) : 0 ≤ p.traceCost n B :=
  mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB p.amplitude.le))
    (pow_nonneg p.pos.le _)

theorem initial_sum (hc : 0 ≤ C) (hι : Dominated ι C) (n : ℕ) (hB : 0 ≤ B)
    {u : p.Path G E M}
    (hz : ∀ i, 7/2 < |G.freq i| → p.mode u i p.start = 0)
    {g : ℤ → Jet E n}
    (hg : ∀ i, ‖g i‖ ≤ B * (Real.sqrt 2 * ‖ι (p.mode u i p.start)‖)) :
    Summable (fun i => (1+|G.freq i|)^n * ‖g i‖) ∧
      (∑' i, (1+|G.freq i|)^n * ‖g i‖) ≤ p.traceCost n B * p.mass ι u := by
  refine WeightedStep.trace_sum (F := p.mode u) (a := n) (ξ := G.freq) (ι := ι)
    (ρ := p.ρ) (v := p.v) (w := p.w) (t := fun i => ‖g i‖) p.one_le
    (mul_nonneg hB p.amplitude.le) (p.hasSum ι hc hι u).summable
    (fun i => ⟨p.energy_nonneg _ _ _,fun _ _ => p.jet_nonneg _ _ _⟩)
    (fun _ => norm_nonneg _) ?_ ?_
  · intro i hi
    have h := hg i
    rw [hz i hi,map_zero,norm_zero,mul_zero,mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  · intro i _
    rw [mul_assoc B]
    exact (hg i).trans (mul_le_mul_of_nonneg_left
      (p.energy_start ι (G.freq i) (p.mode u i)) hB)

end GsqgSingular.FirstGraph.Scale
