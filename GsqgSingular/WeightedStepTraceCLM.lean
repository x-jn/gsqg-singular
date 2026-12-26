/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepGrid
public import GsqgSingular.WeightedStepSliceInitial

@[expose] public section

/-!
# The all-order trace operators at fixed scales

For each integer order, the trace is obtained by lifting the same
initial graph, including when the requested order is above that of
the potential. Injectivity makes every lift canonical.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal (Weights)
open Horizontal.Capped (Grid Space coeff)
open scoped Topology ENNReal

variable {α ε R s u δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0) (m : ℕ) (k : ℝ)

def SelectedAt.lift (h : SelectedAt w σ S U Y L f D F)
    (m : ℕ) (k : ℝ) (N : Course ε M s) : Jet (domain ε) m :=
  (selected_smooth w σ h.2.1 h.2.2.1 h.2.2.2 k N m).choose

theorem SelectedAt.embed_lift (N : Course ε M s) :
    w.embed m (h.lift m k N) = w.embed M (extend (F k N) s) :=
  (selected_smooth w σ h.2.1 h.2.2.1 h.2.2.2 k N m).choose_spec

include hs in
theorem SelectedAt.lift_sub (N N' : Course ε M s) :
    h.lift m k (N-N') = h.lift m k N - h.lift m k N' := by
  apply w.embed_injective m
  rw [_root_.map_sub,h.embed_lift,h.embed_lift,h.embed_lift,h.map_sub hs,extend_sub,
    Pi.sub_apply,_root_.map_sub]

include hs in
theorem SelectedAt.lift_smul (z : ℂ) (N : Course ε M s) :
    h.lift m k (z • N) = z • h.lift m k N := by
  apply w.embed_injective m
  rw [_root_.map_smul,h.embed_lift,h.embed_lift,h.map_smul hs,extend_smul,Pi.smul_apply,_root_.map_smul]

include hs in
theorem SelectedAt.continuous_lift : Continuous (h.lift m k) := by
  refine continuous_iff_continuousAt.mpr fun N => ?_
  obtain ⟨x,x',hx,hx',ht⟩ := (h.source_limit hs k N).2 m
  have he : x = h.lift m k N := w.embed_injective m (hx.trans (h.embed_lift m k N).symm)
  have he' : x' = h.lift m k := funext fun X =>
    w.embed_injective m ((hx' X).trans (h.embed_lift m k X).symm)
  rw [he,he'] at ht
  exact ht

def SelectedAt.traceCLM : Course ε M s →L[ℂ] Jet (domain ε) m where
  toFun := h.lift m k
  map_add' N X := by
    have hm := h.lift_sub hs m k (N+X) X
    rw [add_sub_cancel_right] at hm
    exact sub_eq_iff_eq_add.mp hm.symm
  map_smul' z N := h.lift_smul hs m k z N
  cont := h.continuous_lift hs m k

def constantCLM (u : ℝ) (ε : ℝ) (m : ℕ) :
    Jet (domain ε) m →L[ℂ] Course ε m u where
  toFun := ContinuousMap.const _
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

variable (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

def SelectedAt.startCLM :
    Space G J V (domain ε) M →L[ℂ] Space G H W (domain ε) m :=
  splice G K J H V W (fun j =>
    (constantCLM u ε m).comp (h.traceCLM hs m (G.freq j)))

theorem SelectedAt.startCLM_coeff (N : Space G J V (domain ε) M) (j : ℤ)
    (t : Icc u (0:ℝ)) :
    w.embed m (coeff (h.startCLM hs m G K J H V W N) j t) =
      w.embed M (extend (projected G K F (coeff N) j) s) := by
  rw [SelectedAt.startCLM,splice_coeff]
  by_cases hj : j ∈ labels G K
  · rw [indicator_of_mem hj,projected_in _ _ _ _ hj]
    exact h.embed_lift m _ _
  · rw [indicator_of_notMem hj,projected_out _ _ _ _ hj,extend_zero,Pi.zero_apply]
    change w.embed m 0 = w.embed M 0
    rw [map_zero,map_zero]

theorem SelectedAt.startCLM_high (N : Space G J V (domain ε) M) (j : ℤ)
    (hj : 7/2 < |G.freq j|) :
    coeff (h.startCLM hs m G K J H V W N) j = 0 := by
  refine ContinuousMap.ext fun t => ?_
  apply w.embed_injective m
  rw [h.startCLM_coeff]
  have hz : extend (projected G K F (coeff N) j) s = 0 := by
    by_cases hi : j ∈ labels G K
    · rw [projected_in _ _ _ _ hi]
      exact h.high _ _ hj
    · rw [projected_out _ _ _ _ hi,extend_zero]; rfl
  rw [hz,map_zero]
  exact (map_zero (w.embed m)).symm

end GsqgSingular.WeightedStep

