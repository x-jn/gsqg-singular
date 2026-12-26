/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FlowTorus
public import GsqgSingular.Local
public import GsqgSingular.KineticGrowth
public import GsqgSingular.Prescribe
public import GsqgSingular.Endpoint

@[expose] public section

/-!
# Invariants on the maximal interval and explicit kinetic gain

The law of the scalar here uses unnormalized angular area.
No upper bound on the lifetime is needed for these statements.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff ENNReal Topology
namespace GsqgSingular

variable {α t S : ℝ} {θ : Path} {u : Velocity} {f : Field}

open TorusFlow

theorem Solves.distribution (h : Solves α f S θ u) (a b : Icc 0 S) :
    Measure.map (θ b) (volume.restrict cell) = Measure.map (θ a) (volume.restrict cell) := by
  have ha := (Lifetime.slice h a.property).1.continuous.measurable
  have hb := (Lifetime.slice h b.property).1.continuous.measurable
  have : IsFiniteMeasure (volume.restrict cell) :=
    isFiniteMeasure_restrict.mpr Gradient.cell_compact.measure_ne_top
  ext E hE
  rw [Measure.map_apply hb hE, Measure.map_apply ha hE]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def,
    ← integral_indicator_one (hb hE), ← integral_indicator_one (ha hE)]
  have hi : IntegrableOn ((θ a ⁻¹' E).indicator (1 : Field)) cell :=
    (integrableOn_const Gradient.cell_compact.measure_ne_top).indicator (ha hE)
  have hp : Periodic ((θ a ⁻¹' E).indicator (1 : Field)) := by
    intro x k
    have hx : x + lattice k ∈ θ a ⁻¹' E ↔ x ∈ θ a ⁻¹' E := by
      change θ a (x+lattice k) ∈ E ↔ θ a x ∈ E
      rw [h.periodic a a.property]
    by_cases h₀ : x ∈ θ a ⁻¹' E
    · rw [indicator_of_mem (hx.mpr h₀),indicator_of_mem h₀]
      rfl
    · rw [indicator_of_notMem (hx.not.mpr h₀),indicator_of_notMem h₀]
  rw [← FlowTorus.integral_flow_cell h b a hp hi]
  exact integral_congr_ae (.of_forall fun x => by
    have hx : flow (of_solves h) b a x ∈ θ a ⁻¹' E ↔ x ∈ θ b ⁻¹' E := by
      change θ a (flow (of_solves h) b a x) ∈ E ↔ θ b x ∈ E
      rw [flow_transport h b a x]
    dsimp only
    by_cases h₀ : x ∈ θ b ⁻¹' E
    · rw [indicator_of_mem h₀,indicator_of_mem (hx.mpr h₀)]
      rfl
    · rw [indicator_of_notMem h₀,indicator_of_notMem (hx.not.mpr h₀)])

theorem Solves.range (h : Solves α f S θ u) (a b : Icc 0 S) :
    Set.range (θ b) = Set.range (θ a) := by
  ext r
  exact ⟨fun ⟨x,hx⟩ => ⟨_,(flow_transport h b a x).trans hx⟩,
    fun ⟨x,hx⟩ => ⟨_,(flow_transport h a b x).trans hx⟩⟩

/-- The same scalar distribution and Hamiltonian on the full lifespan.
Both integrability statements come from the genuine solution. -/
theorem smooth_dynamics (ha : 1 < α) (hu : α ≤ 2) (hf : Datum f) :
    ∃ (θ : Path) (u : Velocity) (E : ℝ), Maximal α f θ u ∧
    (∀ T : ℝ, lifetime α f = ENNReal.ofReal T → Diverges α θ T) ∧
    HasSum (fun k => 1/2 * (symbol α k * ‖fourier f k‖ ^ 2)) E ∧
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < lifetime α f →
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      Set.range (θ t) = Set.range f ∧
      HasSum (fun k => 1/2 * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E := by
  obtain ⟨θ,u,h,hd⟩ := localTheory ha hu f hf.regular
  refine ⟨θ,u,hamiltonian α f,h,hd,Hamiltonian.series hu hf.regular,?_⟩
  intro t ht hl
  obtain ⟨he,hm,h₂,hE⟩ := Maximal.invariants hu h ht hl
  obtain ⟨S,htS,hb⟩ := Lifetime.lt_lifetime_iff.mp hl
  have hs := h.solves S (ht.trans_lt htS) (h.extendible S hb)
  let t₀ : Icc 0 S := ⟨0,left_mem_Icc.mpr hs.positive.le⟩
  let t₁ : Icc 0 S := ⟨t,ht,htS.le⟩
  refine ⟨he,hm.trans hf.mean_zero,h₂,?_,?_,?_⟩
  · simpa only [t₀,t₁,hs.initial] using hs.distribution t₀ t₁
  · simpa only [t₀,t₁,hs.initial] using hs.range t₀ t₁
  · rw [← hE]
    exact Hamiltonian.series hu (Lifetime.slice hs t₁.property)

/-- Smooth data with positive short-time kinetic gain, on the actual
unforced orbit and for every real exponent in the open interval. -/
theorem speed_gain (ha : 1 < α) (hu : α < 2) :
    let f : Field := fun x => Real.cos x.1 + Real.cos (x.1 + x.2)
    Datum f ∧ ∃ (θ : Path) (u : Velocity) (c ε : ℝ),
      Maximal α f θ u ∧ 0 < c ∧ 0 < ε ∧ ENNReal.ofReal ε < lifetime α f ∧
      Tendsto (fun t =>
        (mean (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) -
          mean (fun x => (u 0 x).1 ^ 2 + (u 0 x).2 ^ 2)) / t ^ 2) (𝓝[>] 0) (𝓝 c) ∧
      ∀ t ∈ Ioo 0 ε,
        mean (fun x => (u 0 x).1 ^ 2 + (u 0 x).2 ^ 2) <
          mean (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) := by
  intro f
  have he : f = KineticGrowth.initial := by
    funext x
    simp [f,KineticGrowth.initial,KineticGrowth.p,KineticGrowth.q,Constant.wave,Constant.angle_apply]
  rw [he]
  obtain ⟨hd,hg',hc,θ,u,hm,hl,ε,hε,he',hg⟩ := KineticGrowth.nonconservation ha hu
  refine ⟨hd,θ,u,_,ε,hm,hc,hε,he',hl,fun t ht => ?_⟩
  exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hg'.le (sq_nonneg t))) (hg t ht)

end GsqgSingular
