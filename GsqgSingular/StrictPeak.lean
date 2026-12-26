module

public import GsqgSingular.StrictPeakModel
public import GsqgSingular.StrictPeakWitness
public import GsqgSingular.StrictPeakTerminal

@[expose] public section

/-!
# The strict maximum for the actual singular limit

`assemble_strong` uses the same model hypotheses as the finite construction.
`from_finite_choices` keeps the fixed points and the selected subsequence.
`Limit.singularLimit` and `Singularity.symmetric` recover the original statements.
The same trajectory, rescaled by a positive constant, gives every lifetime.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StrictPeak

open SmoothStability

theorem Limit.prescribed {α S : ℝ} {f : ℕ → Smooth} {θ : ℕ → Path} (h : Limit α S f θ) :
    ∃ (p : Smooth) (φ : ℕ → ℕ) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
      StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 p) ∧
      TendstoUniformly (fun n x => θ (φ n) S x - mean p.val) z atTop ∧
      Outcome α S (center p.val) χ v z M A B ∧
      ∀ T : ℝ, 0 < T → Prescribed α T ((S / T) • center p.val)
        (fun t => (S / T) • χ (S / T * t)) (fun t => (S / T) • v (S / T * t)) (S / T * M) := by
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hf,hθ,o⟩ := h
  exact ⟨p,φ,χ,v,z,M,A,B,hφ,hf,hθ,o,fun _ hp => o.prescribed hp⟩

/-- Select one subsequence, then keep every conclusion for that same
trajectory. A fresh scalar or velocity is never chosen in the rescaling. -/
theorem Limit.witness {α S : ℝ} {f : ℕ → Smooth} {θ : ℕ → Path}
    (h : Limit α S f θ) (ha : 1 < α) (hu : α < 2) :
    ∃ (p : Smooth) (φ : ℕ → ℕ) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
      StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 p) ∧
      TendstoUniformly (fun n x => θ (φ n) S x - mean p.val) z atTop ∧
      Outcome α S (center p.val) χ v z M A B ∧ TorusPeak S χ ∧
      ∀ T : ℝ, 0 < T → ∃ E : ℝ,
        Witness α T ((S / T) • center p.val) (fun t => (S / T) • χ (S / T * t))
          (fun t => (S / T) • v (S / T * t)) E (S / T * M) ∧
        TorusPeak T (fun t => (S / T) • χ (S / T * t)) := by
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hf,hθ,o,hp⟩ := h.prescribed
  refine ⟨p,φ,χ,v,z,M,A,B,hφ,hf,hθ,o,o.torus,?_⟩
  intro T hT
  obtain ⟨E,hE⟩ := (hp T hT).witness ha hu
  exact ⟨E,hE,(hp T hT).torus⟩

end GsqgSingular.StrictPeak
