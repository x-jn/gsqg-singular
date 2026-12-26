/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepPhysical
public import GsqgSingular.PropagatorSourceRestriction

@[expose] public section

/-!
# From the common capped source to the physical graph

This form of the continuity theorem allows sources without compact
frequency support. The source differences are measured after constant
left extension on a fixed clock. The actual equation uses the source
only on its own interval.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid)
open Band (density Scales)
open scoped ContDiff Topology

variable {α ε R s δ L P f Q S H D K : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {G : Grid} {F : Family ε M s} {N : ℤ → Course ε M s}
    [IsProbabilityMeasure (density φ)]
    {T : Schedule s 0 δ}
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
    {I : Type*} {l : Filter I} {s' δ' : I → ℝ}
    {T' : ∀ i, Schedule (s' i) 0 (δ' i)}
    {F' : ∀ i, Family ε M (s' i)} {N' : ∀ i, ℤ → Course ε M (s' i)}

/-- Use the same radius parameters on the full interval. -/
theorem wholeScale (hd : DiscardScale L P f Q S H s D) :
    DiscardScale L P f Q S H (-(Q^2)) D :=
  { hd with start := ⟨le_rfl,hd.start.1.trans hd.start.2⟩ }

theorem SelectedAt.common_limit (h : SelectedAt w σ T U Y L f S F)
    (h' : ∀ i, SelectedAt w σ (T' i) U Y L f S (F' i))
    (hd : DiscardScale L P f Q S H s D) (hd' : ∀ i, DiscardScale L P f Q S H (s' i) D)
    (hK : 0 ≤ K) (b c : ℕ)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (T' i).lam)
      (extendLeft s T.lam) l (Icc (-(Q^2)) 0))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (T' i).shear)
      (extendLeft s T.shear) l (Icc (-(Q^2)) 0))
    (hu : Tendsto s' l (𝓝 s))
    (hN : ∀ i, Horizontal.Capped.Finite G (ENNReal.ofReal K) (wholeScale hd).weights
      (fun j => common (-(Q^2)) (N j) - common (-(Q^2)) (N' i j)))
    (ht : Tendsto (fun i => ‖(hN i).toSpace‖) l (𝓝 0)) :
    let X := latticePath G K F N (-(Q^2))
    let X' := fun i => latticePath G K (F' i) (N' i) (-(Q^2))
    LatticeLimit w G K F F' N N' (-(Q^2)) l ∧
    (∀ i, Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (X' i j - X j))) ∧
    Tendsto (fun i => ∑' j, movingMass w σ L P f Q S H b c (G.freq j)
      (X' i j - X j)) l (𝓝 0) := by
  have hp := sourceNorm_of_capped_tendsto (w := w) (F := N) (F' := N') (wholeScale hd)
    hK (fun i => (hd' i).start) b c hN ht
  exact source_continuity w σ G K F N F' N' T' hd hd' hK hlam hshear hu h h' hp.1 hp.2

omit [IsProbabilityMeasure (density φ)] in
theorem LatticeLimit.uniform (h : LatticeLimit w G K F F' N N' (-(Q^2)) l)
    (hz : ∀ k Z, 7/2 < |k| → extend (F k Z) s = 0)
    (hz' : ∀ i k Z, 7/2 < |k| → extend (F' i k Z) (s' i) = 0) :
    let X := latticePath G K F N (-(Q^2))
    let X' := fun i => latticePath G K (F' i) (N' i) (-(Q^2))
    let A := startCoeffs (projected G K F N)
    let A' := fun i => startCoeffs (projected G K (F' i) (N' i))
    (∀ a b : ℕ, b ≤ M →
      TendstoUniformlyOn (fun i (z : Icc (-(Q^2)) (0:ℝ) × ℝ × ℝ) =>
        partialSlice G (atClock (X' i) z.1) a b z.2.1 z.2.2)
        (fun z => partialSlice G (atClock X z.1) a b z.2.1 z.2.2) l (pathRegion ε (-(Q^2)))) ∧
    (∀ a b : ℕ, TendstoUniformlyOn (fun i (z : ℝ × ℝ) =>
        partialSlice G (A' i) a b z.1 z.2)
        (fun z => partialSlice G A a b z.1 z.2) l (univ ×ˢ domain ε)) :=
  ⟨fun a _ hb => lattice_joint_limit w G K F F' N N' h a hb,
    moving_initial_uniform w G K F F' N N' h hz hz'⟩

end GsqgSingular.WeightedStep

