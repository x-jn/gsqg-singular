/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyEnlargement
public import GsqgSingular.RecoveryEnergyBackward

@[expose] public section

/-!
# Exact enlargement via the physical flow

The profile equality is recovered by following the actual transported
scalar. No small-error estimate is converted to an exact plateau.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open MovingFrame TorusFlow


variable {S τ α b c C c' C' k first B β R r d : ℝ} {n i : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {M : ℝ → Mat} {F : Frame S M} {U : Velocity} {h v : ℝ → ℝ}
  {f : Field} {W P : Path}

def subframe (F : Frame τ M) (hs : S ≤ τ) : Frame S M where
  g := F.g
  e := F.e
  g_zero := F.g_zero
  e_zero := F.e_zero
  positive := fun s ht => F.positive s (Icc_subset_Icc_right hs ht)
  unit := fun s ht => F.unit s (Icc_subset_Icc_right hs ht)
  trace := fun s ht => F.trace s (Icc_subset_Icc_right hs ht)
  dg := fun s ht => (F.dg s (Icc_subset_Icc_right hs ht)).mono (Icc_subset_Icc_right hs)
  de := fun s ht => (F.de s (Icc_subset_Icc_right hs ht)).mono (Icc_subset_Icc_right hs)

/-- Only the trajectory ending at the tested point is used. -/
theorem Zone.flat (hz : Zone F d U R h v)
    (hU : Regular S U) (hd : 0 < d)
    (hr : ∀ a ∈ Icc 0 S, ∀ s ∈ Icc a S, F.g a ≤ 2*F.g s)
    (h₁ : 8*r + 4*(∫ s in (0:ℝ)..S, h s) ≤ R)
    (hv : (∫ s in (0:ℝ)..S, v s) ≤ 1/100)
    (h₀ : ∀ x : Point, |x.1| < R → |x.2| < 14/25 → f (d • x) = 1) :
    ∀ x : Point, |x.1| < 2*r → |x.2| < 11/20 →
      passive hU f S (F.A d S x) = 1 := by
  intro x hx hy
  let t : Icc 0 S := ⟨S,right_mem_Icc.mpr hU.positive.le⟩
  let q := tracePath hU t (F.A d S x)
  let X := fun s => F.B d s (q s)
  have hX : X S = x := by
    change F.B d S (tracePath hU t (F.A d S x) t) = _
    rw [trace_start,F.B_A hd (right_mem_Icc.mpr hU.positive.le)]
  have hdX (s : ℝ) (hs : s ∈ Icc 0 S) :
      HasDerivWithinAt X (F.drift s (X s) + F.residual d U s (X s)) (Icc 0 S) s :=
    F.trajectory hU.positive hd (trace_solves hU t _) hs
  have hi := hz.backward hr hdX (by rw [hX]; linarith only [hx,h₁]) (by rwa [hX]) hv
  have hzero := left_mem_Icc.mpr hU.positive.le
  have he : d • X 0 = q 0 := (F.A_zero d (X 0)).symm.trans (F.A_B hd hzero _)
  have hh := h₀ (X 0) (hi 0 hzero).1 (hi 0 hzero).2
  rw [he] at hh
  rw [passive,Function.comp_apply,back_eq hU (right_mem_Icc.mpr hU.positive.le)]
  exact hh

def MovingBudget (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (hS : S ≤ T b) (i : ℕ) : Prop :=
  ∃ (R : ℝ) (h v : ℝ → ℝ),
    Zone (subframe (y i).F hS) (w b i)
      (Clock.physicalVelocity hα hu.le B (datum n z)) R h v ∧
    8*GlobalEnergy.testRadius α b i + 4*(∫ s in (0:ℝ)..S, h s) ≤ R ∧
    (∫ s in (0:ℝ)..S, v s) ≤ 1/100 ∧
    ∀ x : Point, |x.1| < R → |x.2| < 14/25 →
      (Schauder.profile z (i+1)).val (w b i • x) = 1

theorem MovingBudget.flat {hS : S ≤ T b} (hb : MovingBudget hα hu B n z y hS i)
    (hphys : physical hα hu n B z S) (hg : Growth b c' C' n (lengths y)) (hi : i+1 ≤ n) :
    ∀ x : Point, |x.1| < 2 * GlobalEnergy.testRadius α b i → |x.2| < 11/20 →
      strip hα hu.le B (T_pos b) n z (i+1) S ((y i).F.A (w b i) S x) = 1 := by
  obtain ⟨R,h,v,hz,hh,hv,h₀⟩ := hb
  rw [real_strip hphys hS (i+1) (right_mem_Icc.mpr hphys.2.positive.le)]
  exact hz.flat (of_solves hphys.2) (w_pos b i) (fun a ha t ht =>
    hg.ratio i (Nat.le_of_succ_le hi) a t ha.1 ht.1 (ht.2.trans hS)) hh hv h₀

theorem first_coordinate (hf : 0 < first) {x : Point} (hy : |x.2| < 11/20) :
    |(TrialGap.axes (1,0) first x).2| < 11/20 * first := by
  simp only [TrialGap.axes_apply,MovingFrame.rotation_apply,Prod.smul_snd,smul_eq_mul,
    one_mul,zero_mul,add_zero,abs_mul,abs_of_pos hf]
  exact (mul_lt_mul_of_pos_left hy hf).trans_eq (mul_comm _ _)

theorem enlarged_from_budgets (hphys : physical hα hu n B z S)
    (hS : S ≤ T b) (hf : 0 < first) (hg : Growth b c' C' n (lengths y))
    (hseed : Seed hα hu B S β n z W P)
    (hflat : ∀ x : Point, |x.2| < 11/20 * first → W S x = 1)
    (hmove : ∀ i, i+1 ≤ n → MovingBudget hα hu B n z y hS i) :
    Enlarged hα hu B n z y ⟨S,hphys.2.positive.le,hS⟩ := by
  intro j hj x hx hy
  cases j with
  | zero =>
    change strip hα hu.le B (T_pos b) n z 0 S (TrialGap.axes (1,0) first x) = 1
    rw [hseed.exact hphys hf hS (right_mem_Icc.mpr hphys.2.positive.le)]
    exact hflat _ (first_coordinate hf hy)
  | succ i => exact (hmove i hj).flat hphys hg hj x hx hy

theorem enlarged_initial (hα : 1 < α) (hu : α < 2) (B : ℝ) (hf : 0 < first)
    (hflat : ∀ x : Point, |x.2| < 11/20 * first → (Schauder.profile z 0).val x = 1)
    (hmove : ∀ i, i+1 ≤ n → ∀ x : Point, |x.1| < 2 * GlobalEnergy.testRadius α b i →
      |x.2| < 11/20 → (Schauder.profile z (i+1)).val (w b i • x) = 1) :
    Enlarged hα hu B n z y ⟨0,left_mem_Icc.mpr (T_pos b).le⟩ := by
  intro j hj x hx hy
  cases j with
  | zero =>
    change strip hα hu.le B (T_pos b) n z 0 0 (TrialGap.axes (1,0) first x) = 1
    rw [strip_initial]
    exact hflat _ (first_coordinate hf hy)
  | succ i =>
    change strip hα hu.le B (T_pos b) n z (i+1) 0 ((y i).F.A (w b i) 0 x) = 1
    rw [strip_initial,(y i).F.A_zero]
    exact hmove i hj x hx hy

end Geometry
end GsqgSingular.RecoveryEnergy
