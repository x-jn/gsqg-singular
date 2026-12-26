/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTraces
public import GsqgSingular.CarrierTrace

@[expose] public section

/-!
# High-order trace of the localized carrier primitive

Each spatial cutoff power multiplies the entire harmonic shell,
including its zero frequency. The initial estimate is uniform over
the grid size and uses no lower bound on the starting amplitude.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.LateProfile.Initial
open Carrier GraphLevel.Estimates
open PacketBudget (coefficientData)
open Horizontal.Capped (Grid)
open LateGraph (eta)
open StripTimes (q)

variable {α e ω μ Ω T Q r A : ℝ} {φ η : ℝ → ℝ} {f : ℝ → ℂ} {Z : Coeff}
  {p m : ℕ} {D : coefficientData}

theorem tail_eval (p : ℕ) (V : Coeff) (η : ℝ → ℝ) (r x y : ℝ) :
    (∑ j ∈ Finset.Icc 2 p, (η x : ℂ)^j * ((r:ℂ)^j * synth V j x y)).re =
      traceValue 2 p 0 V η r (x,y) := by
  have he :
      (∑ j ∈ Finset.Icc 2 p, (η x : ℂ)^j * ((r:ℂ)^j * synth V j x y)) =
      ∑ j ∈ Finset.Icc 2 p, (r:ℂ)^j * (η x : ℂ)^j * synth V j x y :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [he,traceValue]
  congr 1
  simp only [horizontal,synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    localizedMode,iteratedDeriv_zero,Finset.mul_sum,mul_assoc]

theorem localized_bound (s : Solution α e ω μ φ f p Z)
    (H : Region α e ω φ) (R : Resolves α e ω μ φ)
    (hω : 0 < ω) (hΩ : ω ≤ Ω) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hc : Controlled p e μ Z D)
    (hr : 0 ≤ r) (hr' : r ≤ μ)
    (hq : GraphKernel.ProfileJet e (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hη : Cutoff η (m+1) T) :
    let V := prim α e ω μ φ p Z
    let U := traceValue 2 p 0 V η r
    let E := localizedDerivative p V η r
    (∀ x y, HasDerivAt (fun z => U (z,y)) (E (x,y)) x) ∧
      Bounded (domain e) m (2^m * (primitiveTraceCost p m Ω α Q T D * r)) E := by
  intro V U E
  obtain ⟨hreg,hb⟩ := s.primitive_trace H R hω hΩ hμ hu hD hc hr hr' hq hη
  have hpos : 0 ≤ primitiveTraceCost p m Ω α Q T D :=
    traceCost_nonneg hη.nonneg (bundleCost_nonneg p Ω α Q D m) _ _ _
  refine ⟨fun x y => ?_,Mixed.carrier H.small hreg (mul_nonneg hpos hr) hb⟩
  dsimp only [E,U]
  rw [localized_eq hη.1]
  exact trace_derivative hη.1 2 p 0 V r x y

theorem carrier_budget (hA : 0 < A) (Ω α Q : ℝ) (D : coefficientData) (m p : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {e ω μ Δ r re : ℝ} {G : Grid} {φ : ℝ → ℝ} {f : ℝ → ℂ} {Z : Coeff},
      let η := eta G Δ 0
      let V := prim α e ω μ φ p Z
      let U := traceValue 2 p 0 V η r
      let E := localizedDerivative p V η r
      Solution α e ω μ φ f p Z → Region α e ω φ → Resolves α e ω μ φ →
      0 < ω → ω ≤ Ω → 0 < μ → μ ≤ 1 →
      (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) → Controlled p e μ Z D →
      0 ≤ r → r ≤ μ → r ≤ re →
      GraphKernel.ProfileJet e (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q →
      1 ≤ Δ → Primitive.radius Δ 0 < G.period/2 →
      (∀ x, ∀ y ∈ GraphLevel.bands e, HasDerivAt (fun z => U (z,y)) (E (x,y)) x) ∧
        Bounded (domain e) m (q l ^ A * re) E := by
  obtain ⟨T,_,hcut⟩ := Window.cutoff_bound (m+1)
  filter_upwards [(PacketBudget.tendsto_mass hA).eventually_ge_atTop
    (2^m*primitiveTraceCost p m Ω α Q T D)] with l hl
  intro e ω μ Δ r re G φ f Z η V U E s H R hω hΩ hμ hu hD hc hr hr' hr₀ hq hΔ hP
  obtain ⟨hη,hη'⟩ := hcut hΔ hP
  have hcut' : Cutoff η (m+1) T := ⟨hη,fun i hi x => hη' i hi x⟩
  obtain ⟨hd,hreg⟩ := localized_bound s H R hω hΩ hμ hu hD hc hr hr' hq hcut'
  refine ⟨fun x y _ => hd x y,hreg.enlarge ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul hl hr₀ hr (PacketBudget.mass_pos A l).le

end GsqgSingular.LateProfile.Initial
