/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeTime
public import GsqgSingular.Horizontal.LatticePeriod

@[expose] public section

/-!
# The total-order bounds with separate allowances for distinguished inputs

Pointwise locality of the actual singular symbols provides the hypotheses
for the weighted Lipschitz and quadratic estimates. The correction for
the true periodic kernel keeps its small factor in every time weight.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε L R η r : ℝ} {K : ℝ≥0∞}
    (G : Grid) (W : Weights T) (D : KernelData ε m) (hw : ∀ t, W.w t ≤ 1)

omit [CompactSpace T] in
theorem graph_local : (graph G W D hw).Local := by
  intro n k v z t h
  exact congrArg (D.symbol (W.ω_pos t).le (fun i => G.freq (k i))) (funext h)

omit [CompactSpace T] in
theorem cut_local (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) : (cut G W D hw hR hsame hχ).Local := by
  intro n k v z t h
  exact congrArg₂ (· - ·) (graph_local G W D hw n k v z t h)
    (graph_local G W D.full hw n k v z t h)

omit [CompactSpace T] in
theorem scale_local (V : Weights T) (hχ : LogCutoff D.χ L) (hη : 0 ≤ η)
    (hr : ∀ t, V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2)
    (hd : ∀ t, |V.ω t - W.ω t| ≤ η * W.ω t) :
    (scale G W D hw V hχ hη hr hd).Local := by
  intro n k v z t h
  exact congrArg₂ (· - ·) (graph_local G W D hw n k v z t h)
    (congrArg (D.symbol (V.ω_pos t).le (fun i => G.freq (k i))) (funext h))

omit [CompactSpace T] in
theorem correction_local (H : GraphLevel.ErrorMode.Family ε m) :
    (correction G W H hw).Local := by
  intro n k v z t h
  exact congrArg (H.symbol (W.ω_pos t).le (fun i => G.freq (k i))) (funext h)

variable {G W}

theorem periodic_weighted (H : GraphLevel.ErrorMode.Family ε m)
    (σ : C(T, ℂ)) (s : Set ℤ) (hr : 8*r < 1)
    {u v : Space G K W (domain ε) m} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    let P := (correction G W H hw).series K
    let M := (clock G K W (domain ε) m σ).map
    ‖(project G K W s).map (domain ε) m (M (P.sum u - P.sum v))‖ ≤
      GraphLevel.ErrorMode.Family.lipschitzCost m H.α H.Q r * H.L^(1-H.α) * ‖M (u-v)‖ := by
  refine (project_contract s _).trans (((correction_local G W hw H).lipschitz σ hr hu hv).trans_eq ?_)
  rw [H.operatorCost_formula]
  congr 1
  unfold GraphLevel.ErrorMode.Family.lipschitzCost Series.majorant
  rw [← tsum_mul_right]
  exact tsum_congr fun _ => by ring

end GsqgSingular.Horizontal.Capped
