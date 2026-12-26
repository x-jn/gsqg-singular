/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPrefix
public import GsqgSingular.BareTangentUniform
public import GsqgSingular.BareTangentWind
public import GsqgSingular.OldFlowCost

@[expose] public section

/-!
# An explicit bare path on every trial interval
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.BareTangent

open TorusFlow Scales LayerScale FrameChain
open OldFlow (bareRadius)
open PV.Convolution.Growth (Gevrey)
open Band (Bump)

variable {α e b first B c C S : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
variable {W : ℕ → Schauder.Window} {z : TrialUpdate.Trials W α b first c C}
    {y : ℕ → Stage b} {ha : 1 < α} {hu : α < 2}

def barePath (ha : 1 < α) (hu : α < 2) (φ : ℝ → ℝ) (m : ℕ)
    (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) : Path :=
  let q := Q b (i+1)
  let r := bareRadius α (L b i) q
  let u := wind_regular ha hu B n z y hi h₀ hS
  let a := LayerScale.amplitude α b first (lengths y) (i+1)
  let K := moving (y i).F α (w b i) (Causal.Observed.cutoff α b i) a
  profile K u (seed φ (w b i) r) ⌈q^m⌉₊

theorem barePath_zero (ha : 1 < α) (hu : α < 2) (φ : ℝ → ℝ) (m : ℕ)
    (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) :
    barePath ha hu φ m B n z y hi h₀ hS 0 =
      seed φ (w b i) (bareRadius α (L b i) (Q b (i+1))) :=
  initial _ _ _ _

theorem barePath_prefix (ha : 1 < α) (hu : α < 2) (φ : ℝ → ℝ) (m : ℕ)
    (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) :
    EqOn (barePath ha hu φ m B n z y hi h₀ hS)
      (barePath ha hu φ m B n z y hi (T_pos b) le_rfl) (Icc 0 S) := by
  unfold barePath
  exact profile_prefix _ _ hS (fun _ _ => rfl) _ _ _

theorem eventually_path (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) :
    ∀ᶠ b : ℝ in atTop, ∀ {W : ℕ → Schauder.Window} {first c C : ℝ}
    (m : ℕ) (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) {S : ℝ} (h₀ : 0 < S) (hS : S ≤ T b),
      let P := barePath ha hu φ m B n z y hi h₀ hS
      Family (fun s : Icc 0 S => P s) ∧ Family (fun s : Icc 0 S => timeRate S P s) ∧
      (∀ s : Icc 0 S, SmoothPeriodic (P s)) ∧
      ∀ s : Icc 0 S, ∀ k : ℕ, ∀ x, ∀ v : Fin k → Point,
        HasDerivWithinAt (fun t => iteratedFDeriv ℝ k (P t) x v)
          (iteratedFDeriv ℝ k (timeRate S P s) x v) (Icc 0 S) s := by
  filter_upwards [eventually_size ha hu] with b hb
  intro W first c C m B n z y i hi S h₀ hS P
  let u := wind_regular ha hu B n z y hi h₀ hS
  have hf := seed_regular hφ he hgev (w_pos b i) (hb i).2.1 (hb i).2.2.1
  have h := wind_family ha hu B n z y hi hS
  let a := LayerScale.amplitude α b first (lengths y) (i+1)
  have hK := moving_valid (y i).F ha hu (w_pos b i) (Causal.Observed.cutoff_pos α b i) hS a
  let N := ⌈Q b (i+1)^m⌉₊
  exact ⟨profile_family hK u h hf N, timeRate_family hK u h hf N,
    profile_regular hK u h hf N, profile_rate_jet hK u h hf N⟩

end GsqgSingular.BareTangent
