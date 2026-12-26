/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueTrial
public import GsqgSingular.BareTangentAttached
public import GsqgSingular.BareTangentReady

@[expose] public section

/-!
# One pasted profile for all compatible prefixes
-/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.BareGlue
open Scales FrameChain
open BareTangent (barePath barePath_prefix recoveredEstimate attached)
open EarlyProfile (Spatial)
open RecoveryEnergy (span central region)
open GlobalEnergy (frame SupBound FinReg)

variable {α b first e B c C S K : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    {W Wb V : Path}

theorem attached_prefix (ha : 1 < α) (hu : α < 2) (φ : ℝ → ℝ) (m : ℕ)
    (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials Ω α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) (V : Path) :
    EqOn (attached y i (barePath ha hu φ m B n z y hi h₀ hS) V)
      (attached y i (barePath ha hu φ m B n z y hi (T_pos b) le_rfl) V) (Icc 0 S) := by
  intro t ht
  unfold attached
  rw [barePath_prefix ha hu φ m B n z y hi h₀ hS ht]

set_option maxHeartbeats 700000 in
/-- The estimates use one path, defined before the prefix is chosen. -/
theorem interior_profile (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (hK : 493 ≤ K) (hq : 2 ≤ Q b (i+1))
    (hconf : ∀ t ∈ Icc 0 S, Confined (frameRadius α b i) (W t-Wb t))
    (hflat : ∀ t ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ frameRadius α b i → |x.2| ≤ 1/2 →
      W t x = 1 ∧ Wb t x = 1)
    (hv : Spatial S 8 (W-Wb))
    (hn : ∀ t ∈ Icc 0 S, PlaneBound 8 (W t-Wb t) (Q b (i+1)^K))
    (he : ∀ t ∈ Icc 0 S, Function.Even (W t-Wb t))
    (hj : ∀ t ∈ Icc 0 S, JetBound (4*frameRadius α b i) 12
      ((barePath ha hu φ m B n z y hi h₀ hS t ∘ (y i).F.A (w b i) t)-Wb t)
      (exp (-15000*Q b (i+1)^m))) :
    let G := attached y i (barePath ha hu φ m B n z y hi (T_pos b) le_rfl) (W-Wb)
    Spatial S 8 G ∧
    ∀ t ∈ Icc 0 S,
      let δ := span y first t (i+1)
      let f := frame δ (MovingFrame.rotation ((y i).F.e t)) (G t)
      FinReg 8 (G t) ∧ SupBound δ 8 (G t) (Q b (i+1)^(K+1)) ∧ Function.Even (G t) ∧
      (∀ x ∈ central α b i, |x.2| ≤ 1/2 → f x = 1) ∧
      JetBound (2*frameRadius α b i) 8 (f-W t) (exp (-100*Q b (i+1)^m)) ∧
      ∀ j < i+1, ∀ x ∈ tsupport (G t), ∀ x' ∉ region α first y t j,
        span y first t j / 10 ≤ PV.radius (x'-x) := by
  intro G
  have heq := attached_prefix ha hu φ m B n z y hi h₀ hS (W-Wb)
  have hD : 0 < frameRadius α b i := exp_pos _
  have hM := pow_nonneg (Q_pos b (i+1)).le m
  refine ⟨spatial_congr (h.attached_spatial hv hconf) heq,?_⟩
  intro t ht δ f
  have hz := h.glued_full ht (hconf t ht) (fun x _ hx =>
    BareTangent.plateau_difference (hconf t ht)
      (fun y hy hy' => (hflat t ht y hy hy').1)
      (fun y hy hy' => (hflat t ht y hy hy').2) x hx)
  have hbound := h.attached_bound (V := W-Wb) hK hq hconf
    (fun s hs => ⟨hv.1 s hs,hn s hs⟩) t ht
  have heven := h.attached_even (V := W-Wb) he hconf t ht
  have hjet := h.attached_center (W := W) (Wb := Wb) (k := 12)
    (A := exp (-15000*Q b (i+1)^m)) hconf
    (fun s hs => (hj s hs).lower le_rfl
      (show 3*frameRadius α b i ≤ 4*frameRadius α b i by linarith only [hD])) t ht
  rw [heq ht] at hbound heven hjet
  exact ⟨hbound.1,hbound.2,heven,hz.1,
    (hjet.lower (by decide : 8 ≤ 12)
      (show 2*frameRadius α b i ≤ 3*frameRadius α b i by linarith only [hD])).mono
      (exp_le_exp.mpr (by linarith only [hM])),hz.2⟩

end GsqgSingular.BareGlue
