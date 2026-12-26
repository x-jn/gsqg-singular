/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseValues
public import GsqgSingular.GraphLevelResponseShift
public import GsqgSingular.WeightedStepResponse

@[expose] public section

/-!
# Selected jet responses solve the lifted graph equation

Time is rebased from [−S,0] to [0,S] before evaluating the derivative.
The physical prefactor of the forcing is the same as for the generator.
-/

noncomputable section
open Set
namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open Time (J)
open Hyperplane (Schedule)
open WeightedStep (Course extend extend_on IsResponse)
open Propagator (StripProfile)

variable {S ε l k α : ℝ} {m n N : ℕ} {hN : 0 < N} {V : Weights (J S)}
    {D : Family ε m} {φ : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000

theorem frozen_read (w : StripProfile α ε φ) (h : 0 ≤ S) (hl : 0 < l)
    {z F : Time.Curves S ε m} {X Y : Course ε m (-S)}
    (hz : ∀ s : Icc (-S) 0, X s = z ⟨s.val+S,Time.shift_mem s.property⟩)
    (hF : ∀ s : Icc (-S) 0, Y s = F ⟨s.val+S,Time.shift_mem s.property⟩)
    (hr : IsResponse w (Schedule.frozen (-S) 0 l 0 hl.le le_rfl) k Y X)
    (t : J S) (y : domain ε) :
    HasDerivWithinAt (Time.read h y z)
      (GraphKernel.generator α φ (l*k) (value 0 (z t)) y +
        Complex.I * ↑(l*k) * coord (domain ε) m 0 (F t) y) (J S) t := by
  have hx (s : ℝ) (hs : s ∈ Icc (-S) 0) : extend X s = z ⟨s+S,Time.shift_mem hs⟩ :=
    (extend_on _ hs).trans (hz ⟨s,hs⟩)
  have hy (s : ℝ) (hs : s ∈ Icc (-S) 0) : extend Y s = F ⟨s+S,Time.shift_mem hs⟩ :=
    (extend_on _ hs).trans (hF ⟨s,hs⟩)
  have hd : HasDerivWithinAt (extend X)
      (w.generatorCLM m (l*k) 0 (extend X (t-S)) + (Complex.I * ↑(l*k)) • extend Y (t-S))
      (Icc (-S) 0) (t-S) := hr _ (Time.unshift_mem t.property)
  rw [Time.unshift_value (f := z) hx t,Time.unshift_value (f := F) hy t] at hd
  have he := Time.read_deriv_shifted h (f := z) hx t y hd
  rw [map_add,add_apply,w.generatorCLM_apply,map_smul,smul_apply,smul_eq_mul,zero_mul,
    Complex.ofReal_zero,mul_zero,zero_mul,sub_zero] at he
  exact he

/-- The first-grid response relation used for the correction z, with F the
potential before applying the horizontal derivative. -/
theorem follows_of_atoms (R : D.TorusResponse V (Mixed.first N hN))
    (w : StripProfile D.α ε φ) (hS : 0 < S) (hl : 0 < l)
    (hω : ∀ t, V.ω t = l) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hn : n+1 ≤ m) {z F : Strip V (Mixed.first N hN) ε m}
    {zᵢ Fᵢ : ℤ → Course ε m (-S)}
    (hz : ∀ i (s : Icc (-S) 0), zᵢ i s =
      coeff z ((i:ℝ)/N) ⟨s.val+S,Time.shift_mem s.property⟩)
    (hF : ∀ i (s : Icc (-S) 0), Fᵢ i s =
      coeff F ((i:ℝ)/N) ⟨s.val+S,Time.shift_mem s.property⟩)
    (hr : ∀ i : ℤ, IsResponse w (Schedule.frozen (-S) 0 l 0 hl.le le_rfl)
      ((i:ℝ)/N) (Fᵢ i) (zᵢ i)) :
    Time.Follows hS.le z (Time.scaledX hn (R.plane.L z + F)) := by
  apply (R.follows_iff_atoms hS.le w.bump hq hc hχ hn z F).mpr
  intro i t y
  rw [hω t]
  exact frozen_read w hS.le hl (z := coeff z ((i:ℝ)/N)) (F := coeff F ((i:ℝ)/N))
    (X := zᵢ i) (Y := Fᵢ i) (hz i) (hF i) (hr i) t y

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
