/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeStrong
public import GsqgSingular.Horizontal.LatticeFree

@[expose] public section

/-!
# The graph and cutoff estimates with one free input

The free input is measured in C⁰ or τ at the selected frequency. All
other inputs have the first-order estimate when m is one. The output
includes every mode, with subadditive exponential cap and one time
allowance at each slot.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {m : ℕ} {ε R B : ℝ} (D : KernelData ε m)

theorem observed_tau (u : Space G K W (domain ε) m) (j : ℤ) :
    observedWeight (tauMap (Strong.profile D) m) u j =
      ⨆ t, (atFreq W K (G.freq j)).factor (G.freq j) t * tau D.q (value 0 (coeff u j t)) := by
  simp only [observedWeight, tauMap_norm]

variable (u : ∀ l, Space G K (U l) (domain ε) m) (i : ι)

def other (W : Weights T) (k : ι → ℤ) (t : T) :=
  ∏ l ∈ Finset.univ.erase i, A (W.ω t) (G.freq (k l)) (coeff (u l) (k l) t)

theorem other_nonneg (W : Weights T) (k : ι → ℤ) (t : T) : 0 ≤ other u i W k t :=
  Finset.prod_nonneg fun _ _ => A_nonneg (W.ω_pos t).le _ _

namespace Family
variable (F : Family G U W (domain ε) m)

def Pair (B : ℝ) : Prop :=
  F.Free (component (domain ε) m 0) u i B ∧ F.Free (tauMap (Strong.profile D) m) u i B

theorem pair (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hB : 0 ≤ B)
    (h : ∀ k t, ∃ M : ℝ → ℂ,
      (∀ y : domain ε, component (domain ε) m 0 (F.symbol k (paths u k) t) y = M y) ∧
      (∀ y ∈ domain ε, ‖M y‖ ≤ B * other u i W k t *
        ‖component (domain ε) m 0 (coeff (u i) (k i) t)‖) ∧
      tau D.q M ≤ B * other u i W k t * tau D.q (value 0 (coeff (u i) (k i) t))) :
    F.Pair D u i B := by
  constructor
  · refine F.free _ u i hω hB fun k t => ?_
    obtain ⟨M,he,hb,_⟩ := h k t
    change _ ≤ B * (‖component (domain ε) m 0 (coeff (u i) (k i) t)‖ * other u i W k t)
    rw [mul_comm _ (other u i W k t), ← mul_assoc]
    have := other_nonneg u i W k t
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    rw [he]
    exact hb y y.property
  · refine F.free _ u i hω hB fun k t => ?_
    obtain ⟨M,he,_,hb⟩ := h k t
    rw [tauMap_norm_rep _ _ _ he, tauMap_norm]
    exact hb.trans_eq (by unfold other; ring)

end Family

variable [FirstCountableTopology T] [Nonempty ι]
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)

theorem graph_free :
    (graphFamily G W D hω hρ hw).Pair D u i (Strong.kernelCost D (Fintype.card ι)) := by
  refine Family.pair D u i _ hω (Strong.kernelCost_nonneg D _) fun k t => ?_
  let Z := D.tuple (W.ω_pos t).le (fun l => G.freq (k l)) (fun l => coeff (u l) (k l) t)
  have he : Z.c * Z.Q * 8^Fintype.card ι *
      (∏ j ∈ Finset.univ.erase i, A Z.ω (Z.k j) (Z.u j)) * (∫ z, majorant Z.α z ∂strip) =
      Strong.kernelCost D (Fintype.card ι) * other u i W k t := by
    simp only [Z, KernelData.tuple, Strong.kernelCost, other]
    ring
  have hz := Z.free i
  dsimp only at hz
  rw [he] at hz
  refine ⟨Z.base,?_,hz⟩
  intro y
  rw [component_eq _ _ (Nat.zero_le m)]
  exact Z.output_apply y

def cutFamily (G : Grid) (hR : 0 < R)
    (hsame : ∀ r, |r| ≤ R → D.χ r = 1) (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) : Family G U W (domain ε) m :=
  lift G W (fun k => D.kernel W (fun i => G.freq (k i)) -
    D.full.kernel W (fun i => G.freq (k i)))
    (D.cutoffCost R * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι)
    (by have := D.cutoffCost_nonneg hR; positivity) hω hρ hw
    (fun _ => D.cutoff_kernel W hR hsame hχ _)

def cutFreeCost (R : ℝ) (n : ℕ) := D.c * D.Q * 8^n * (6 * tailMass D.α R)

theorem cutFreeCost_nonneg (hR : 0 < R) (n : ℕ) : 0 ≤ cutFreeCost D R n := by
  have hc := D.hc
  have hq := (Strong.profile D).nonneg
  have ha := sub_pos.mpr D.ha
  unfold cutFreeCost tailMass
  positivity

theorem cut_free (hR : 0 < R)
    (hsame : ∀ r, |r| ≤ R → D.χ r = 1) (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) :
    (cutFamily D G hR hsame hχ hω hρ hw).Pair D u i (cutFreeCost D R (Fintype.card ι)) := by
  refine Family.pair D u i _ hω (cutFreeCost_nonneg D hR _) fun k t => ?_
  let Z := D.tuple (W.ω_pos t).le (fun l => G.freq (k l)) (fun l => coeff (u l) (k l) t)
  have he : Z.c * Z.Q * 8^Fintype.card ι *
      (∏ j ∈ Finset.univ.erase i, A Z.ω (Z.k j) (Z.u j)) * (6 * tailMass Z.α R) =
      cutFreeCost D R (Fintype.card ι) * other u i W k t := by
    simp only [Z, KernelData.tuple, cutFreeCost, other]
    ring
  have hz := Z.cutoff_free hR hsame hχ i
  dsimp only at hz
  rw [he] at hz
  refine ⟨fun y => Z.base y - Z.full.base y,?_,hz⟩
  intro y
  rw [component_eq _ _ (Nat.zero_le m)]
  exact congrArg₂ (· - ·) (Z.output_apply y) (Z.full.output_apply y)

end GsqgSingular.Horizontal.Capped
