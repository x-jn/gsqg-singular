/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileActiveExample

@[expose] public section

/-!
# Selecting a single family across scales

Once c, C and the gSQG exponent are fixed, both the trace and the
regularization radius are fixed at each scale. The witnesses are
chosen before requesting any energy or residual estimate.
-/

noncomputable section
open Set Filter
open scoped ContDiff

namespace GsqgSingular.EarlyProfile.Example
open StripTimes (q)
open EarlyKernel (Kd)
open PacketBudget (radius)
open TimeChange (longitudinal transverse speed)

/-- The exact transport and the same perturbation at every order. -/
def Realized (α c C l S : ℝ) (W : Path) : Prop :=
  let v := active α C l W
  let u := W - slow
  let V := interaction α C l W
  S ∈ Ioo 0 (l^40) ∧
    TimeChange.freq 1 (l^40) (frame l).g S = q l ^ StripTimes.exponent α ∧
    Admissible S W ∧ W S = terminal (amplitude c l) ∧ 0 < u S (0,17/16) ∧
    (∀ t ∈ Icc 0 S, Set.range (W t) = Icc 0 1 ∧ ∀ x, W t (-x) = W t x) ∧
    (∃ k, Drift S k v) ∧ Transport S v W ∧ Difference S v V slow u ∧ CompactSlab S u ∧
    ∀ n : ℕ, Spatial S (n+1) v ∧ Spatial S (n+1) W ∧
      Spatial S n (rightHandSide v W) ∧ Spatial S (n+1) u ∧
      Spatial S (n+1) V ∧ Spatial S n (source v V slow u)

theorem realize {α c : ℝ} (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∃ S W, Realized α c C l S W := by
  filter_upwards [active_family ha hb C,eventually_gt_atTop (0:ℝ)] with l h hl
  obtain ⟨S,hS,hjoin,W,_,hw⟩ := h
  have hp := amplitude_mem hc hl
  let a : Amplitude := ⟨amplitude c l,Ioc_subset_Icc_self hp⟩
  obtain ⟨had,ht,hv,hr⟩ := hw a
  exact ⟨S,W a,hS,hjoin,had,ht,by rw [hv]; exact hp.1,hr⟩

theorem selection {α c : ℝ} (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (C : ℝ) :
    ∃ (S : ℝ → ℝ) (W : ℝ → Path), ∀ᶠ l in atTop, Realized α c C l (S l) (W l) := by
  classical
  choose! S W h using fun (l : ℝ) (hl : ∃ t w, Realized α c C l t w) => hl
  refine ⟨S,W,?_⟩
  filter_upwards [realize ha hb hc C] with l hl
  exact h l hl

/-- Test the selected profile against the original, unregularized
local velocity. The two exterior fields are zero in this example. -/
def defect (α C l : ℝ) (W : Path) : Path :=
  fun t x => rightHandSide (active α C l W) W t x + fderiv ℝ (W t) x
    (affine (longitudinal (frame l)) (transverse (frame l)) t x +
      speed α (q l*1) (l^40) (frame l).g t • Kd α (radius α 20 l) (W t) x)

end GsqgSingular.EarlyProfile.Example
