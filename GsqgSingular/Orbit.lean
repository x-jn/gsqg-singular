/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Checkpoint

@[expose] public section

/-! # Joint regularity and conservation on any one maximal history -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace GsqgSingular
open TorusFlow

variable {α t S T : ℝ} {θ : Path} {u : Velocity} {f : Field}

/-- All nonnegative real powers are integrated over the angular cell.
The finiteness conclusion is separate from the equality of integrals. -/
theorem Solves.powers (h : Solves α f S θ u) (a b : Icc 0 S)
    {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x => |θ a x| ^ p) cell ∧
    mean (fun x => |θ a x| ^ p) = mean (fun x => |θ b x| ^ p) := by
  have reg (t : Icc 0 S) : IntegrableOn (fun x => |θ t x| ^ p) cell :=
    (((Lifetime.slice h t.property).1.continuous.abs.rpow_const
      (fun _ => Or.inr hp)).continuousOn).integrableOn_compact Gradient.cell_compact
  have per : Periodic (fun x => |θ b x| ^ p) :=
    fun x k => by dsimp only; rw [h.periodic _ b.property x k]
  refine ⟨reg a,?_⟩
  unfold mean
  rw [← FlowTorus.integral_flow_cell h a b per (reg b)]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [flow_transport h a b x])
/-- This includes the degenerate closed interval ending at zero. -/
theorem Maximal.closed_regular (hm : Maximal α f θ u) (h₀ : 0 ≤ S)
    (hS : ENNReal.ofReal S < lifetime α f) :
    ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
    ContDiffOn ℝ ∞ u.uncurry (Icc 0 S ×ˢ (univ : Set Point)) := by
  obtain ⟨r,hr,hs⟩ := Lifetime.lt_lifetime_iff.mp hS
  have h := hm.solves r (h₀.trans_lt hr) (hm.extendible r hs)
  have sub : Icc 0 S ×ˢ (univ : Set Point) ⊆ Icc 0 r ×ˢ univ :=
    fun _ hz => ⟨Icc_subset_Icc_right hr.le hz.1,hz.2⟩
  exact ⟨h.smooth.mono sub,h.velocitySmooth.mono sub⟩
theorem Maximal.powers (hm : Maximal α f θ u) (ht : 0 ≤ t)
    (hL : ENNReal.ofReal t < lifetime α f) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x => |θ t x| ^ p) cell ∧
    mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p) := by
  obtain ⟨r,hr,hs⟩ := Lifetime.lt_lifetime_iff.mp hL
  have h := hm.solves r (ht.trans_lt hr) (hm.extendible r hs)
  simpa only [h.initial] using h.powers ⟨t,ht,hr.le⟩ ⟨0,left_mem_Icc.mpr h.positive.le⟩ hp

/-- Conservation along the chosen trajectory. -/
theorem Maximal.dynamics (ha : 1 < α) (hu : α ≤ 2) (hf : Datum f)
    (hm : Maximal α f θ u) :
    ∃ E : ℝ, HasSum (fun k => 1/2 * (symbol α k * ‖fourier f k‖ ^ 2)) E ∧
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < lifetime α f →
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      Set.range (θ t) = Set.range f ∧
      (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |θ t x| ^ p) cell ∧
        mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
      HasSum (fun k => 1/2 * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E := by
  obtain ⟨ψ,v,E,h,_,hh,hv⟩ := smooth_dynamics ha hu hf
  refine ⟨E,hh,?_⟩
  intro t ht hl
  obtain ⟨he,h₀,h₂,hd,hr,hH⟩ := hv t ht hl
  obtain ⟨hθ,hu'⟩ := Lifetime.maximal_unique h hm ht hl
  unfold FiniteEnergy at he
  rw [hθ,hu'] at he
  rw [hθ] at h₀ h₂ hd hr hH
  exact ⟨he,h₀,h₂,hd,hr,fun _ hp => hm.powers ht hl hp,hH⟩

end GsqgSingular
