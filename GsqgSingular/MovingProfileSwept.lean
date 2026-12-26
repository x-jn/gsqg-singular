/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileResult
public import GsqgSingular.OldFlowBox

@[expose] public section

/-!
# Drift bounds on arbitrary physical prefixes

This estimate uses the same scalar as the matrix. Only a plateau
on the three-quarter slab and the zeroth-order range are needed to
control the velocity on the narrower observation slab.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open EarlyKernel OldField Scales FrameChain
open Causal.Observed (cutoff)
open PV.Convolution (squareVelocity action)

variable {α b d S t : ℝ} {i : ℕ} {W : Path} {y : Stage b} {v : ℝ → ℝ}

theorem zero_field (α d : ℝ) (x : Point) : Kd α d 0 x = 0 := by
  simp [Kd,squareVelocity,action]

theorem inner_speed (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ} {f : Field} {x : Point},
      small ≤ d → Uniform 1 f → Core f → |x.2| ≤ 13/20 → ‖Kd α d f x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := local_estimates ha hu
  refine ⟨C,hC,?_⟩
  intro d f x hd hf hc hx
  have hb : Uniform 0 0 := ⟨measurable_const,fun _ => by simp⟩
  have hh : Core 0 := fun _ _ => rfl
  have he := (h hd hf hb hc hh hx zero_le_one).1 (fun y _ => by simpa using hf.bound y)
  rwa [zero_field,sub_zero,mul_one] at he

theorem drift_sup {C : ℝ}
    (hh : ∀ x : Point, |x.2| ≤ 13/20 → ‖Kd α d (W t) x‖ ≤ C) :
    (∀ x : Point, |x.2| ≤ 13/20 →
      |v t * (Kd α d (W t) x).2| ≤ drift α d v W t) ∧
      0 ≤ drift α d v W t := by
  let F := fun z : Inner => |v t * (Kd α d (W t) z.val).2|
  have hb : BddAbove (range F) := by
    refine ⟨|v t| * C,forall_mem_range.mpr ?_⟩
    intro z
    rw [show F z = |v t * (Kd α d (W t) z.val).2| from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hh _ z.property)) (abs_nonneg _)
  exact ⟨fun x hx => le_ciSup hb ⟨x,hx⟩,
    (abs_nonneg _).trans (le_ciSup hb ⟨0,by norm_num⟩)⟩

theorem cutoff_small (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i, small ≤ cutoff α b i :=
  eventually_all_L (cutoff_lower ha hu)

theorem swept_small :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, L b (i+1)^(-37:ℝ) ≤ 1/200 := by
  have h : Tendsto (fun l : ℝ => l^(-37:ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 37)
  filter_upwards [eventually_all_L (h.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/200)))] with b hb i
  exact hb (i+1)

theorem Swept.prefix (hs : Swept α b i y W) (ht : S ∈ Icc 0 (T b))
    (hL : L b (i+1)^(-37:ℝ) ≤ 1/200)
    (hh : ∀ t ∈ Icc 0 (T b), 0 ≤ drift α (cutoff α b i) (y.speed α i) W t) :
    let g := drift α (cutoff α b i) (y.speed α i) W
    OldFlow.Budget g 0 S ∧ (∫ t in (0:ℝ)..S, g t) ≤ 1/200 := by
  intro g
  have h : OldFlow.Budget g 0 (T b) := ⟨hs.1,hh⟩
  exact ⟨⟨h.sub le_rfl ht.1 ht.2,fun t hx => hh t (Icc_subset_Icc_right ht.2 hx)⟩,
    (h.part le_rfl ht.1 ht.2).trans (hs.2.trans hL)⟩

end GsqgSingular.MovingProfile
end
