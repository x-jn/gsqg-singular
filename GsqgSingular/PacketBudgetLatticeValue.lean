/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetKernelValue

@[expose] public section

/-!
# Identification of the trailing residual in the unweighted lattice

The zeroth graph increment cancels because the two unperturbed
potentials are identical. The term that remains at degree one is
the action of the linear operator on the higher carrier shells.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (strip greenConstant)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 860000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {W : Weights T} {G : Grid} {K : ℝ≥0∞} {ε α d r : ℝ} {m p : ℕ}
    {D : KernelData ε m} {φ χ η : ℝ → ℝ} {Z : Carrier.Coeff}

def reducedValue (D : KernelData ε m) (hw : ∀ t, W.w t ≤ 1) (t : T)
    (x : ℝ) (y : domain ε) (U U₁ : Space G K W (domain ε) m) :=
  let F := graph G W D hw
  observe G K W m t x y ((F.series K).sum U) -
    observe G K W m t x y ((F.family 0).operator K (fun _ => U₁))

theorem observe_packet_difference (hD : KernelMatch D χ d α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ d)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hη : Measurable η)
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y)
    (hw : ∀ t, W.w t ≤ 1) (t : T) (x : ℝ) (y : domain ε)
    (U V : Space G K W (domain ε) m) (hu : ‖U‖ ≤ 1/32) (hv : ‖V‖ ≤ 1/32)
    (hU : ∀ X (Y : domain ε), observe G K W m t X Y U = Carrier.polynomial p Z (r*η X) X Y)
    (hV : ∀ X (Y : domain ε), observe G K W m t X Y V = Carrier.polynomial p Z (r*η x) X Y) :
    let F := graph G W D hw
    observe G K W m t x y ((F.series K).sum U) -
        observe G K W m t x y ((F.series K).sum V) =
      (packetError χ d α φ (W.ω t) Z p r η x y : ℂ) := by
  have hi := observe_packet hD hχ hd hZ hη hreal hw t U hu hU x y
  have hj := observe_packet hD hχ hd hZ (η := fun _ => η x)
    measurable_const hreal hw t V hv hV x y
  refine (congrArg₂ (fun a b : ℂ => a-b) hi hj).trans ?_
  rw [← Complex.ofReal_sub,sub_sub_sub_cancel_right,packetError]

theorem observe_trailing (hD : KernelMatch D χ d α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ d)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hη : Measurable η)
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y)
    (hw : ∀ t, W.w t ≤ 1) (t : T) (x : ℝ) (y : domain ε)
    (U V U₁ V₁ : Space G K W (domain ε) m) (hu : ‖U‖ ≤ 1/32) (hv : ‖V‖ ≤ 1/32)
    (hU : ∀ X (Y : domain ε), observe G K W m t X Y U = Carrier.polynomial p Z (r*η X) X Y)
    (hV : ∀ X (Y : domain ε), observe G K W m t X Y V = Carrier.polynomial p Z (r*η x) X Y)
    (hU₁ : ∀ X (Y : domain ε), observe G K W m t X Y U₁ =
      ((r * η X:ℝ):ℂ) * Carrier.synth Z 1 X Y)
    (hV₁ : ∀ X (Y : domain ε), observe G K W m t X Y V₁ =
      ((r * η x:ℝ):ℂ) * Carrier.synth Z 1 X Y) :
    reducedValue D hw t x y U U₁ - reducedValue D hw t x y V V₁ =
      trailingError χ d α φ (W.ω t) Z p r η x y := by
  have h₀ := observe_packet_difference hD hχ hd hZ hη hreal hw t x y U V hu hv hU hV
  have h₁ := observe_first_difference hD hw t x y U₁ V₁ hU₁ hV₁
  refine Eq.trans ?_ (congrArg₂ (fun a b : ℂ => a-b) h₀ h₁)
  dsimp only [reducedValue]
  abel

end GsqgSingular.PacketBudget
