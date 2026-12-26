module

public import GsqgSingular.PropagatorTracked
public import GsqgSingular.WeightedStepCapped
public import GsqgSingular.WeightedStepGridLimit

@[expose] public section

/-! # The weighted lattice operator with moving coefficients and source

The source is continuous after constant extension into the common
space of the iteration. At each parameter the geometric selection is
made with the same terminal data. The family of operators need not be
assumed continuous. At fixed cap the outputs and all their initial
jets converge in every fixed output weight space.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid coeff)
open Band (Scales density)
open LateGraph (Moving)
open LateIteration (Tracked)
open WeightedStep (SelectedAt Family LatticeLimit projected latticePath movingMass
  partialSlice atClock pathRegion startCoeffs)
open scoped Topology ENNReal

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

variable {α ε R L P f Q S q D K : ℝ} {φ : ℝ → ℝ} {M : ℕ} {G : Grid}
    [IsProbabilityMeasure (density φ)] {w : StripProfile α ε φ}
    {σ : Scales (α-1) R ε} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {T : Type*} [TopologicalSpace T]
    {B : T → Moving} {δ : T → ℝ} {A : ∀ x, Schedule (B x).a 0 (δ x)}
    {F : ∀ x, Family ε M (B x).a} {N : ∀ x, (B x).Paths G K (domain ε) M}

/-- At fixed scales, graph mass, initial traces and the spatial
derivatives of the reconstructed functions use one selection. -/
theorem tracked_selection (h : ∀ x, SelectedAt w σ (A x) U Y L f S (F x))
    (H : DiscardScale L P f Q S q (-(Q^2)) D)
    (hK : 0 ≤ K) (b c : ℕ)
    (ha : ∀ x, (B x).a ∈ Icc (-(Q^2)) (-S))
    (hs : Continuous (fun x => (B x).a))
    (hlam : ∀ x, TendstoUniformlyOn (fun y => extendLeft (B y).a (A y).lam)
      (extendLeft (B x).a (A x).lam) (𝓝 x) (Icc (-(Q^2)) 0))
    (hshear : ∀ x, TendstoUniformlyOn (fun y => extendLeft (B y).a (A y).shear)
      (extendLeft (B x).a (A x).shear) (𝓝 x) (Icc (-(Q^2)) 0))
    (hn : Tracked (Icc (-(Q^2)) 0) N) :
    let X := fun x => latticePath G K (F x) (coeff (N x)) (-(Q^2))
    let Z := fun x => startCoeffs (projected G K (F x) (coeff (N x)))
    (∀ J W, Continuous (fun x => (h x).gridCLM (u := -(Q^2)) (B x).interval
      G K (ENNReal.ofReal K) J (B x).W W (N x))) ∧
    (∀ (v : ℝ) m J W, Continuous (fun x => (h x).startCLM (u := v) (B x).interval m
      G K (ENNReal.ofReal K) J (B x).W W (N x))) ∧
    ∀ x, LatticeLimit (s' := fun y => (B y).a) w G K (F x) F (coeff (N x))
        (fun y => coeff (N y)) (-(Q^2)) (𝓝 x) ∧
      ((∀ y, Summable (fun j => movingMass w σ L P f Q S q b c (G.freq j)
        (X y j - X x j))) ∧
      Tendsto (fun y => ∑' j, movingMass w σ L P f Q S q b c (G.freq j)
        (X y j - X x j)) (𝓝 x) (𝓝 0)) ∧
      (∀ r n : ℕ, n ≤ M →
        TendstoUniformlyOn (fun y (z : Icc (-(Q^2)) (0:ℝ) × ℝ × ℝ) =>
          partialSlice G (atClock (X y) z.1) r n z.2.1 z.2.2)
          (fun z => partialSlice G (atClock (X x) z.1) r n z.2.1 z.2.2)
          (𝓝 x) (pathRegion ε (-(Q^2)))) ∧
      (∀ r n : ℕ, TendstoUniformlyOn (fun y (z : ℝ × ℝ) =>
        partialSlice G (Z y) r n z.1 z.2)
        (fun z => partialSlice G (Z x) r n z.1 z.2) (𝓝 x) (univ ×ˢ domain ε)) := by
  intro X Z
  have hd (x : T) : DiscardScale L P f Q S q (B x).a D := { H with start := ha x }
  have ht (x : T) := (h x).common_limit (G := G) (s' := fun y => (B y).a)
    (δ' := δ) (T' := A) (F' := F) (N := coeff (N x)) (N' := fun y => coeff (N y))
    h (hd x) hd hK b c (hlam x) (hshear x) (hs.tendsto x)
    (tracked_capped_finite H hK N x) (tracked_capped_tendsto H hK hn x)
  refine ⟨fun J W => continuous_iff_continuousAt.mpr fun x => ?_,
    fun v m J W => continuous_iff_continuousAt.mpr fun x => ?_,
    fun x => ⟨(ht x).1,(ht x).2,?_⟩⟩
  · exact (h x).grid_tendsto (s' := fun y => (B y).a) (δ' := δ) (S' := A) (F' := F)
      (J := ENNReal.ofReal K) (V := (B x).W) (G := G) (K := K)
      (J' := fun _ => ENNReal.ofReal K) (V' := fun y => (B y).W) (N := N x) (N' := N)
      (B x).interval h (fun y => (B y).interval) (ht x).1 J W
  · exact (h x).start_tendsto (s' := fun y => (B y).a) (δ' := δ) (S' := A) (F' := F)
      (J := ENNReal.ofReal K) (V := (B x).W) (G := G) (K := K)
      (J' := fun _ => ENNReal.ofReal K) (V' := fun y => (B y).W) (N := N x) (N' := N)
      (B x).interval h (fun y => (B y).interval) (ht x).1 m J W
  · exact (ht x).1.uniform (Q := Q) (h x).high (fun y => (h y).high)

end GsqgSingular.Propagator
