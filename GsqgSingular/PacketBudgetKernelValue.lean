/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetFirstIntegral
public import GsqgSingular.PacketBudgetLeading

@[expose] public section

/-!
# Lattice observation of the masked carrier

The density, Green constant, horizontal localization and fractional
power must coincide in both descriptions of the kernel. These four
equalities are recorded by KernelMatch.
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

structure KernelMatch (D : KernelData ε m) (χ : ℝ → ℝ) (d α : ℝ) (φ : ℝ → ℝ) : Prop where
  power : D.α = α
  constant : D.c = greenConstant α
  cutoff : D.χ = fun s => χ (s/d)
  density : D.q = fun y => (GraphLevel.signedDensity φ y:ℂ)

theorem KernelMatch.agrees (hD : KernelMatch D χ d α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ d) :
    GraphKernel.Agrees (GraphKernel.cutoff χ d α (greenConstant α)) D.α D.c D.χ := by
  rw [hD.power,hD.constant,hD.cutoff]
  exact GraphKernel.agrees_cutoff _ _ hχ hd

theorem masked_measurable (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hη : Measurable η) (p : ℕ) (r : ℝ) :
    Measurable (fun z : Point => Carrier.displacement p Z (r * η z.1) z) := by
  unfold Carrier.displacement Carrier.polynomial Carrier.synth
  apply Complex.continuous_re.measurable.comp
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul
  · fun_prop
  apply Finset.measurable_sum
  intro k _
  obtain ⟨u,hu⟩ := hZ j k 0
  apply Measurable.mul
  · unfold GraphKernel.phase
    fun_prop
  · rw [←hu]
    exact (GraphKernel.value_measurable 0 u).comp measurable_snd

theorem observe_packet (hD : KernelMatch D χ d α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ d)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hη : Measurable η)
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y)
    (hw : ∀ t, W.w t ≤ 1) (t : T)
    (U : Space G K W (domain ε) m) (hu : ‖U‖ ≤ 1/32)
    (hf : ∀ x (y : domain ε), observe G K W m t x y U = Carrier.polynomial p Z (r*η x) x y)
    (x : ℝ) (y : domain ε) :
    observe G K W m t x y (((graph G W D hw).series K).sum U) =
      ((packetPotential χ d α φ (W.ω t) Z p r η (x,y) -
        GraphLevel.graphPotential (GraphKernel.cutoff χ d α (greenConstant α)) (W.ω t)
          (GraphLevel.signedDensity φ) 0 (x,y) : ℝ) : ℂ) := by
  have hrep : Represents U t (fun z => Carrier.displacement p Z (r * η z.1) z) := by
    rintro ⟨X,Y⟩ hY
    change value 0 _ Y = (Carrier.displacement p Z (r * η X) (X,Y) : ℂ)
    rw [Carrier.value_inside _ hY,hreal]
    exact hf X ⟨Y,hY⟩
  exact graph_physical D hD.density (hD.agrees hχ hd) hw hu
    (masked_measurable hZ hη p r) hrep (x,y) y.property

theorem observe_first_difference (hD : KernelMatch D χ d α φ)
    (hw : ∀ t, W.w t ≤ 1) (t : T) (x : ℝ) (y : domain ε)
    (U V : Space G K W (domain ε) m)
    (hu : ∀ X (Y : domain ε), observe G K W m t X Y U =
      ((r * η X:ℝ):ℂ) * Carrier.synth Z 1 X Y)
    (hv : ∀ X (Y : domain ε), observe G K W m t X Y V =
      ((r * η x:ℝ):ℂ) * Carrier.synth Z 1 X Y) :
    let L := ((graph G W D hw).family 0).operator K
    observe G K W m t x y (L (fun _ => U)) -
      observe G K W m t x y (L (fun _ => V)) =
      linearPacketError χ d α φ (W.ω t) Z r η x y := by
  intro L
  obtain ⟨hi,h1⟩ := first_integral D hw U t
    (fun X Y => ((r * η X:ℝ):ℂ) * Carrier.synth Z 1 X Y) hu x y
  obtain ⟨hj,h2⟩ := first_integral D hw V t
    (fun X Y => ((r * η x:ℝ):ℂ) * Carrier.synth Z 1 X Y) hv x y
  refine (congrArg₂ (fun a b : ℂ => a-b) h1 h2).trans ?_
  rw [← integral_sub hi hj,linearPacketError]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [firstDensity,hD.power,hD.constant,hD.cutoff,hD.density,
    linearDensity,Complex.ofReal_mul]
  ring

end GsqgSingular.PacketBudget
