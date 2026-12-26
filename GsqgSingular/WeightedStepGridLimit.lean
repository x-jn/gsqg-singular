/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepTraceCLM
public import GsqgSingular.WeightedStepContinuity

@[expose] public section

/-!
# Joint convergence into the fixed weighted lattice spaces

The source path spaces can have varying left endpoints and different
weights. Only the output clock, grid, cutoff and output weights are
fixed in the target of each limit.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal (Weights)
open Horizontal.Capped (Grid Space coeff place_continuous)
open scoped ENNReal Topology

variable {α ε R s u v δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    {G : Grid} {K : ℝ} {J : ℝ≥0∞} {V : Weights (Icc s (0:ℝ))}
    {I : Type*} {l : Filter I} {s' δ' : I → ℝ}
    {S' : ∀ i, Schedule (s' i) 0 (δ' i)} {F' : ∀ i, Family ε M (s' i)}
    {J' : I → ℝ≥0∞} {V' : ∀ i, Weights (Icc (s' i) (0:ℝ))}
    (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (h' : ∀ i, SelectedAt w σ (S' i) U Y L f D (F' i))

    (hs' : ∀ i, s' i ≤ 0)
    {N : Space G J V (domain ε) M} {N' : ∀ i, Space G (J' i) (V' i) (domain ε) M}
    (ht : LatticeLimit w G K F F' (coeff N) (fun i => coeff (N' i)) u l)

include ht in
theorem SelectedAt.grid_tendsto (H : ℝ≥0∞) (W : Weights (Icc u (0:ℝ))) :
    Tendsto (fun i => (h' i).gridCLM (hs' i) G K (J' i) H (V' i) W (N' i)) l
      (𝓝 (h.gridCLM hs G K J H V W N)) := by
  simp only [SelectedAt.gridCLM,splice_apply]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hj' := (labels_finite G K).mem_toFinset.mp hj
  have h₀ := (ht j).1
  simp only [projected_in G K _ _ hj'] at h₀
  exact ((place_continuous G H W j).tendsto _).comp h₀

include ht in
theorem SelectedAt.start_tendsto (m : ℕ) (H : ℝ≥0∞) (W : Weights (Icc v (0:ℝ))) :
    Tendsto (fun i => (h' i).startCLM (hs' i) m G K (J' i) H (V' i) W (N' i)) l
      (𝓝 (h.startCLM hs m G K J H V W N)) := by
  simp only [SelectedAt.startCLM,splice_apply]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hj' := (labels_finite G K).mem_toFinset.mp hj
  obtain ⟨x,x',hx,hx',hx''⟩ := (ht j).2 m
  simp only [projected_in G K _ _ hj'] at hx hx'

  have he : x = h.lift m (G.freq j) (coeff N j) :=
    w.embed_injective m (hx.trans (h.embed_lift m _ _).symm)
  have he' : x' = fun i => (h' i).lift m (G.freq j) (coeff (N' i) j) :=
    funext fun i => w.embed_injective m ((hx' i).trans ((h' i).embed_lift m _ _).symm)
  rw [he,he'] at hx''
  exact ((place_continuous G H W j).tendsto _).comp
    (((constantCLM v ε m).continuous.tendsto _).comp hx'')

end GsqgSingular.WeightedStep

