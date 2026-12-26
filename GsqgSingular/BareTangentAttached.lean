/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentDivision
public import GsqgSingular.BareGlueInitial

@[expose] public section

/-!
# The attached wave outside the time partition

The regularity and spatial estimates refer to a single global path.
Every slab is its restriction. All available interior derivatives of
the error pass through the periodization without loss.
-/

noncomputable section
open Set
open scoped Real ContDiff
namespace GsqgSingular.BareTangent

open Scales FrameChain
open RecoveryEnergy (Divided span)
open BareGlue (Confined frameRadius division paste paste_even paste_error_jet
  spatial_congr family_spatial slab slab_spatial PlaneBound JetBound)
open EarlyProfile (Spatial)
open GlobalEnergy (SupBound FinReg frame)

variable {α b first B c C S K : ℝ} {φ : ℝ → ℝ} {m n i N : ℕ}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    {τ ℓ : ℕ → ℝ} {W Wb : Path}

def attached (y : ℕ → Stage b) (i : ℕ) (P V : Path) : Path :=
  fun s => paste ((y i).F.δ (w b i) s) ((y i).F.e s) (P s) (V s)

theorem attached_slab (ha : 1 < α) (hu : α < 2)
    (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials Ω α b first c C)
    (y : ℕ → Stage b) (i N : ℕ) (τ ℓ : ℕ → ℝ) (P V : Path) (l : ℕ) (t : ℝ) :
    (division ha hu B n z y i N τ ℓ P V).G l t = attached y i P V (t+τ l) := rfl

theorem recoveredEstimate.attached_spatial (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {k : ℕ} {V : Path} (hv : Spatial S k V)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s)) :
    Spatial S k (attached y i (barePath ha hu φ m B n z y hi h₀ hS) V) := by
  let P := barePath ha hu φ m B n z y hi h₀ hS
  have hP : Spatial S k P := family_spatial h.1.2.1 k
  have hR (s : ℝ) (hs : s ∈ Icc 0 S) :
      2*(y i).F.δ (w b i) (s+0)*frameRadius α b i < 1 := by
    rw [add_zero]
    exact h.small s hs
  refine spatial_congr (slab_spatial (y i).F (w_pos b i) le_rfl hS
    (add_zero S).le hP hv hconf hR) ?_
  intro s _
  simp only [slab,attached,add_zero,P]

theorem recoveredEstimate.attached_even (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {V : Path} (hv : ∀ s ∈ Icc 0 S, Function.Even (V s))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s)) :
    ∀ s ∈ Icc 0 S, Function.Even (attached y i (barePath ha hu φ m B n z y hi h₀ hS) V s) := by
  intro s hs
  have ht := Icc_subset_Icc_right hS hs
  have hp := h.1.2.2.2.2.2 ⟨s,hs⟩
  exact paste_even (hconf s hs) ((y i).F.δ_pos (w_pos b i) ht)
    ((y i).F.unit s ht) (h.small s hs) hp.2.1 (hv s hs)

theorem recoveredEstimate.attached_bound (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {V : Path} (hK : 493 ≤ K) (hq : 2 ≤ Q b (i+1))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s))
    (hv : ∀ s ∈ Icc 0 S, ContDiff ℝ (8:ℕ) (V s) ∧ PlaneBound 8 (V s) (Q b (i+1)^K)) :
    let G := attached y i (barePath ha hu φ m B n z y hi h₀ hS) V
    ∀ s ∈ Icc 0 S, FinReg 8 (G s) ∧ SupBound (span y first s (i+1)) 8 (G s) (Q b (i+1)^(K+1)) := by
  intro G s hs
  exact BareGlue.profile_bound (F := (y i).F) (w_pos b i) hS (hconf s hs)
    (h.small s hs) hq hK hs h.1 (hv s hs).1 (hv s hs).2

theorem recoveredEstimate.attached_center (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {k : ℕ} {A : ℝ}
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hj : ∀ s ∈ Icc 0 S, JetBound (3*frameRadius α b i) k
      ((barePath ha hu φ m B n z y hi h₀ hS s ∘ (y i).F.A (w b i) s) - Wb s) A) :
    let G := attached y i (barePath ha hu φ m B n z y hi h₀ hS) (W-Wb)
    ∀ s ∈ Icc 0 S, JetBound (3*frameRadius α b i) k
      (frame (span y first s (i+1)) (MovingFrame.rotation ((y i).F.e s)) (G s) - W s) A := by
  intro G s hs u hu' x hx
  have ht := Icc_subset_Icc_right hS hs
  have hδ := (y i).F.δ_pos (w_pos b i) ht
  have he := (y i).F.unit s ht
  have hR : 2*(y i).F.δ (w b i) s*frameRadius α b i < 1 := h.small s hs
  have hD : 2*(y i).F.δ (w b i) s*(3*frameRadius α b i) ≤ π :=
    by linarith only [hR,Real.pi_gt_three]
  exact le_trans (le_of_eq (congrArg (|·|) (paste_error_jet (hconf s hs) hδ he hR hD
    (BareGlue.box_norm hx) (barePath ha hu φ m B n z y hi h₀ hS s) u)))
    (hj s hs u hu' x hx)

end GsqgSingular.BareTangent
