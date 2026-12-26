/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripInitial
public import GsqgSingular.CarrierStripScale
public import GsqgSingular.CarrierStripPhysical

@[expose] public section

/-!
# All-order trace and conjugation estimates for the first grid
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {S α ε ω R L : ℝ} {m n p N : ℕ} {V : Weights (Time.J S)} {hN : 0 < N}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {r : C(Time.J S, ℝ)}
    {D : coefficientData}

def TraceBounds (h : 0 ≤ S) (u : Strip V (Mixed.first N hN) ε m)
    (C : ℕ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ a, ∃ g, Time.InitialJet h u a g ∧
    Summable (Time.startWeight N a g) ∧ ∑' i, Time.startWeight N a g i ≤ C a * r₀

def startCost (R : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  totalCost R R p D (m+m)

theorem first_traces (hN : 0 < N) (V : Weights (Time.J S)) (m : ℕ) (h : 0 ≤ S)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hp : 1 ≤ p)
    (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hsize : Entries p ε (L^(-40:ℝ)) Z D)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hr : ∀ t, |r t| ≤ L^(-78:ℝ)) :
    TraceBounds h (wave V (first N hN) m s.regular r p) (startCost R p D) (L^(-78:ℝ)) ∧
    TraceBounds h (wave V (first N hN) m s.regular r 1) (startCost R p D) (L^(-78:ℝ)) := by
  let U := Time.startWeights S zero_lt_one
  have hu (k : ℕ) := strip_at_scale (first N hN) k s H res hp hd hsize
    (W := U) (fun _ => hR) (zero_le_one.trans hR)
    (ρ := R) (fun _ => zero_le_one.trans hR) hL (fun _ => rfl) hr
  constructor
  · intro a
    exact initial_jet_le h hN V m a s.regular r p (hu (a+a)).2.2
  · intro a
    apply initial_jet_le h hN V m a s.regular r 1
    refine (hu (a+a)).1.trans (mul_le_mul_of_nonneg_right ?_ (scale_budget hL).2.1.le)
    exact le_add_of_nonneg_right (tailCost_nonneg (zero_le_one.trans hR) _ _ _ _)

def Spatial (V : Weights (Time.J S)) (hN : 0 < N) (h : 0 ≤ S)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(Time.J S, ℝ))
    (f : ℝ → ℂ) (R L : ℝ) (p : ℕ) (D : coefficientData) : Prop :=
  ∀ m,
    let w := wave V (first N hN) m hZ r p
    let v := wave V (first N hN) m hZ r 1
    ‖w‖ ≤ totalCost R R p D m * L^(-78:ℝ) ∧
    ‖v‖ ≤ leadCost R R m D * L^(-78:ℝ) ∧
    ‖w-v‖ ≤ tailCost R R p D m * L^2 * (L^(-78:ℝ))^2 ∧
    KernelData.Hermitian w ∧ KernelData.Hermitian v ∧
    Reflected (-1) w ∧ Reflected (-1) v ∧
    (∀ t, Time.OddAt w t) ∧ (∀ t, Time.OddAt v t) ∧
    TraceBounds h w (startCost R p D) (L^(-78:ℝ)) ∧
    TraceBounds h v (startCost R p D) (L^(-78:ℝ)) ∧
    (∀ t : Time.J S, ∀ x, ∀ y ∈ GraphLevel.bands ε,
      Time.column h w 0 ((t,x),y) = displacement p Z (r t) (x,y)) ∧
    (∀ t : Time.J S, ∀ x, ∀ y ∈ GraphLevel.bands ε,
      Time.column h v 0 ((t,x),y) = r t * GraphKernel.firstWave f (x,y))

theorem first_spatial (hN : 0 < N) (V : Weights (Time.J S)) (h : 0 ≤ S)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hf : Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f)
    (hp : 1 ≤ p) (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z)
    (hsize : Entries p ε (L^(-40:ℝ)) Z D)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hω : ∀ t, V.ω t ≤ R) (hρ : ∀ t, V.ρ t ≤ R)
    (hw : ∀ t, V.w t = 1) (hr : ∀ t, |r t| ≤ L^(-78:ℝ)) :
    Spatial V hN h s.regular r f R L p D := by
  intro m w v
  obtain ⟨hv,ht,hu⟩ := strip_at_scale (first N hN) m s H res hp hd hsize hω
    (zero_le_one.trans hR) hρ hL hw hr
  have ho := solution_odd V (first N hN) m r s H res hf
  have hs := solution_hermitian V (first N hN) m r s H res hf
  obtain ⟨hu₀,hv₀⟩ := first_traces hN V m h s H res hp hd hsize hR hL hr
  exact ⟨hu,hv,ht,hs p,hs 1,ho p,ho 1,(ho p).oddAt,(ho 1).oddAt,hu₀,hv₀,
    fun t x _ hy => column_wave V _ _ s r h t x hy,
    fun t x _ hy => column_pair V _ _ s r h t x hy⟩

end GsqgSingular.Carrier.Lift
