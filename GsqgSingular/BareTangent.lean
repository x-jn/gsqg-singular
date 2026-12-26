/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentActual
public import GsqgSingular.BareTangentPlateau

@[expose] public section

/-!
# Uniform estimate and plateau for the unmodulated trial profile

The input data are all measured on the old rows. For one large enough
base, every truncation and prefix with the matrix recovery, growth and
trajectory conditions admits the explicit profile below. Its error is
for the bare equation, before the packet is added.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open TorusFlow MovingFrame Scales FrameChain LayerScale
open OldFlow (samples CommonGrowth)
open OldField (rowVelocity PlateauPrefix tube)
open PV.Convolution.Growth (Gevrey)
open Band (Bump)

variable {α e b first c C c' C' S : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}

theorem eventually_profile (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) (hm : 1 ≤ m)
    (hc : 0 < c) (C C' floor : ℝ) (M : ℕ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → L b 0 ^ (-floor) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : TrialUpdate.Trials W α b first c C)
        (B : ℝ) (n : ℕ) (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first (lengths y) j) →
        ∀ (h₀ : 0 < S) (hS : S ≤ T b), 1 ≤ R → ∀ i (hi : i ≤ n),
        PlateauPrefix ha hu B n z y i R S →
        (∀ t ∈ Icc 0 S, (y i).M t = Causal.Observed.matrix ha hu.le B (T_pos b) n z i t) →
        let F := (y i).F
        let q := Q b (i+1)
        let D := exp (α/100 * √(L b i))
        let r := D*q^1000
        let f := seed φ (w b i) r
        let core := Metric.closedBall (0:Point) (w b i*r)
        let U := rowVelocity ha hu B n z y i
        let u := wind_regular ha hu B n z y hi h₀ hS
        ∀ (P : ℝ → Set Point) (V : Velocity),
          CommonGrowth (samples U V P) F.g 0 S (q^5) →
          (∀ t ∈ Icc 0 S, Convex ℝ (P t) ∧ P t ⊆ tube first R y M i t) →
          (∀ t : Icc 0 S, transported u core t ⊆ P t ∧
            transported u core t ⊆ Metric.closedBall 0 1) →
          let a := LayerScale.amplitude α b first (lengths y) (i+1)
          let K := moving F α (w b i) (Causal.Observed.cutoff α b i) a
          let G := profile K u f ⌈q^m⌉₊
          bareEstimate K u a q m f (copies core) G ∧
          ∀ (t : Icc 0 S) (x : Point), |x.1| ≤ 4*D → |x.2| ≤ 1/2 →
            F.pull (w b i) G t x = 1 := by
  filter_upwards [eventually_trial ha hu hφ he hgev hm hc C C' floor M,
    eventually_plateau ha hu hφ he hc C C' floor] with b ht hp
  intro first hf hfloor W z B n y c' R S hg heq h₀ hS hR i hi hpl hM
    F q D r f core U u P V hG hP hcore a K G
  have hh : bareEstimate K u a q m f (copies core) G :=
    ht first hf hfloor W z B n y hg heq h₀ hS hR i hi hpl P V hG hP hcore
  exact ⟨hh,hp first hf hfloor W z B n y hg heq hS hR i hi hpl hM hh⟩

end GsqgSingular.BareTangent
