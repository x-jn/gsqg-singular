/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldPhysical
public import GsqgSingular.PreparedOldSymmetry
public import GsqgSingular.PreparedYoungWindow
public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# The physical field and its extension by the common band window

Solenoidality is asserted for the prepared field before multiplication
by the window. In the central part of the two bands the fields agree.
-/

noncomputable section
open Real Filter Set
open scoped ContDiff Topology ComplexConjugate
namespace GsqgSingular.PreparedOld
open StripTimes PacketBudget

variable {α C₀ C H lo l : ℝ}

theorem coeff_real (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) (j : ℕ) (z : ℂ) :
    conj (iteratedDeriv j (coeff C H lam P n) z) =
      iteratedDeriv j (coeff C H lam P (-n)) (conj z) :=
  sharpHat_conj _ _ _ _ _ _ _

theorem coeff_even (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (coeff C H lam P (-n)) (-z) =
      (-1:ℂ)^j * iteratedDeriv j (coeff C H lam P n) z :=
  sharpHat_parity (potential_even P (box_pos α l)) _ _ _ _ _ _

theorem stream_odd {φ : Field} (hf : ContDiff ℝ ∞ φ)
    (he : ∀ z, φ (-z) = φ z) (z : Point) :
    Synthesis.rotatedGradient φ (-z) = - Synthesis.rotatedGradient φ z := by
  have hh : φ ∘ (fun y : Point => -y) = φ := funext he
  have ht := (hf.differentiable (by simp) (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  change HasFDerivAt (φ ∘ fun y : Point => -y) _ z at ht
  rw [hh] at ht
  simp [Synthesis.rotatedGradient, ht.fderiv]

theorem solenoidal (H : ℝ) (hΞ : 0 < cutoff α C C₀ l) {lam : ℝ}
    (hl : 0 < lam) (P : Input α C₀ l) :
    OldField.Solenoidal (speed C H lam P) := by
  have hs : ContDiff ℝ ∞ (stream C H lam P) :=
    plane_smooth hΞ (div_pos hl (cells_pos H l)) _ _
  exact ⟨stream_smooth hs, stream_odd hs (plane_even (potential_even P (box_pos α l)) _ _ _),
    stream_div hs⟩

def localized (C H lam : ℝ) (P : Input α C₀ l) := mask PreparedYoung.window (speed C H lam P)

theorem localized_core (C H lam : ℝ) (P : Input α C₀ l) (z : Point)
    (hy : 7/10 ≤ |z.2|) (hy' : |z.2| ≤ 13/10) :
    localized C H lam P z = speed C H lam P z := by
  rw [localized,mask,PreparedYoung.window,PreparedYoung.ζ_one hy hy',one_smul]

theorem localized_zero (C H lam : ℝ) (P : Input α C₀ l) (z : Point)
    (hy : |z.2| ≤ 3/5 ∨ 7/5 ≤ |z.2|) : localized C H lam P z = 0 := by
  rw [localized,mask,PreparedYoung.window,PreparedYoung.ζ_zero hy,zero_smul]

theorem localized_smooth (H : ℝ) (hΞ : 0 < cutoff α C C₀ l) {lam : ℝ}
    (hl : 0 < lam) (P : Input α C₀ l) : ContDiff ℝ ∞ (localized C H lam P) :=
  mask_smooth PreparedYoung.window_smooth (solenoidal H hΞ hl P).smooth

theorem localized_odd (H : ℝ) (hΞ : 0 < cutoff α C C₀ l) {lam : ℝ}
    (hl : 0 < lam) (P : Input α C₀ l) (z : Point) :
    localized C H lam P (-z) = - localized C H lam P z := by
  simp only [localized,mask,PreparedYoung.window,Prod.snd_neg,PreparedYoung.ζ_even,
    (solenoidal H hΞ hl P).odd, smul_neg]

theorem localized_estimate (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      lo/l^2 ≤ lam → lam ≤ exp ((2*H+1)*l) →
      ∀ n ≤ m, ∀ z : Point,
        ‖iteratedFDeriv ℝ n (localized C H lam P) z‖ ≤ physicalPower α C l :=
  field_physical ha hu hH hC hC₀ hlo PreparedYoung.window_smooth
    PreparedYoung.windowCost_nonneg PreparedYoung.window_bound
    (fun _ h => PreparedYoung.ζ_zero (Or.inr (by linarith))) m

end GsqgSingular.PreparedOld
