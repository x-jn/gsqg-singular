/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalEnvelope

@[expose] public section

/-!
# Causal retraction with a delayed Lipschitz bound

The size constraint applies at all times. The slope constraint starts at
`a`. Every admissible prefix is fixed independently of all later values.
-/

noncomputable section

open Set
open scoped NNReal
namespace GsqgSingular.Causal

variable {T : ℝ} {a b : Time T} {R L : ℝ≥0} {f g : Scalar T} {d : ℝ}

/-- Saturation to the prescribed symmetric range. -/
def clip (R : ℝ≥0) (f : Scalar T) : Scalar T :=
  ⟨fun t => min (R : ℝ) (max (-(R : ℝ)) (f t)), by fun_prop⟩

theorem clip_bounded (R : ℝ≥0) (f : Scalar T) (t : Time T) :
    |clip R f t| ≤ R :=
  abs_le.mpr ⟨le_min (neg_le_self R.coe_nonneg) (le_max_left _ _), min_le_left _ _⟩

theorem clip_fixed (h : ∀ t ≤ b, |f t| ≤ R) : EqOn (clip R f) f (Iic b) := by
  intro t ht
  obtain ⟨h₀, h₁⟩ := abs_le.mp (h t ht)
  exact (congrArg (min (R : ℝ)) (max_eq_right h₀)).trans (min_eq_right h₁)

theorem clip_stable (R : ℝ≥0) : PrefixStable (clip (T := T) R) := by
  apply PrefixStable.of_order
  intro t d f g hd h
  change min (R : ℝ) (max (-(R : ℝ)) (f t)) ≤ min (R : ℝ) (max (-(R : ℝ)) (g t)) + d
  rw [← min_add_add_right, ← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hd)
    (max_le_max (le_add_of_nonneg_right hd) (h t le_rfl))

/-- First clip, then impose the upward and downward constraints in order. -/
def project (a : Time T) (R L : ℝ≥0) : Scalar T → Scalar T :=
  upper a L ∘ lower a L ∘ clip R

theorem project_stable (a : Time T) (R L : ℝ≥0) : PrefixStable (project a R L) :=
  (upper_stable a L).comp ((lower_stable a L).comp (clip_stable R))

theorem project_nonexpansive (a : Time T) (R L : ℝ≥0) :
    LipschitzWith 1 (project a R L) :=
  (project_stable a R L).nonexpansive

theorem project_causal (a : Time T) (R L : ℝ≥0) (h : EqOn f g (Iic b)) :
    EqOn (project a R L f) (project a R L g) (Iic b) :=
  (project_stable a R L).causal h

theorem project_before (R L : ℝ≥0) (f : Scalar T) (hb : b ≤ a) :
    project a R L f b = clip R f b := by
  have hs (g : Scalar T) : LipschitzOnWith L g (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hu t hv => ?_
    have he := le_antisymm (hu.2.trans (hb.trans hv.1)) (hv.2.trans (hb.trans hu.1))
    simp [he]
  change upper a L (lower a L (clip R f)) b = _
  exact (upper_fixed (hs _) (mem_Iic.mpr le_rfl)).trans
    (lower_fixed (hs _) (mem_Iic.mpr le_rfl))

theorem project_bounded (a : Time T) (R L : ℝ≥0) (f : Scalar T) (t : Time T) :
    |project a R L f t| ≤ R :=
  upper_bounded a L (lower_bounded a L (clip_bounded R f)) t

theorem project_lipschitz (a : Time T) (R L : ℝ≥0) (f : Scalar T) :
    LipschitzOnWith L (project a R L f) (Ici a) :=
  envelopes_lipschitz a L (clip R f)

theorem project_fixed (hR : ∀ t ≤ b, |f t| ≤ R) (hL : LipschitzOnWith L f (Icc a b)) :
    EqOn (project a R L f) f (Iic b) := by
  have hl := ((lower_stable a L).causal (clip_fixed hR)).trans (lower_fixed hL)
  exact ((upper_stable a L).causal hl).trans (upper_fixed hL)

theorem project_idempotent (a : Time T) (R L : ℝ≥0)
    (f : Scalar T) :
    project a R L (project a R L f) = project a R L f := by
  ext t
  exact project_fixed (b := t) (fun s _ => project_bounded a R L f s)
    ((project_lipschitz a R L f).mono Icc_subset_Ici_self) (mem_Iic.mpr le_rfl)

end GsqgSingular.Causal
