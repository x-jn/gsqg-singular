/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSliceInitial
public import GsqgSingular.WeightedStepFirstContinuity
public import GsqgSingular.WeightedStepContinuity

@[expose] public section

/-!
# Dependence in all spatial derivatives of the initial slice
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid)
open Band (density Scales)
open scoped ContDiff Topology

variable {α ε R s k L C P f u : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {I : Type*} {l : Filter I} {s' : I → ℝ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (G : Grid) (K : ℝ) (F : Family ε M s) (F' : ∀ i, Family ε M (s' i))
    (N : ℤ → Course ε M s) (N' : ∀ i, ℤ → Course ε M (s' i))

theorem moving_initial_uniform (h : LatticeLimit w G K F F' N N' u l)
    (hz : ∀ k Z, 7/2 < |k| → extend (F k Z) s = 0)
    (hz' : ∀ i k Z, 7/2 < |k| → extend (F' i k Z) (s' i) = 0)
    (a b : ℕ) :
    let X := startCoeffs (projected G K F N)
    let X' := fun i => startCoeffs (projected G K (F' i) (N' i))
    TendstoUniformlyOn (fun i (z : ℝ × ℝ) => partialSlice G (X' i) a b z.1 z.2)
      (fun z => partialSlice G X a b z.1 z.2) l (univ ×ˢ domain ε) := by
  intro X X'
  have hX : CutAt G (7/2) X := lattice_high G K F N hz
  have hX' (i : I) : CutAt G (7/2) (X' i) := lattice_high G K (F' i) (N' i) (hz' i)
  obtain ⟨x,x',hx,hx',_,ht⟩ := ev_cont_initial w G K F F' N N' b h
  exact hX.partial_limit w (B := x) (P := x') hX' hx hx' le_rfl (ht a).2

variable [IsProbabilityMeasure (density φ)]

theorem first_initial_uniform {F : Family ε M (-(L^40))}
    {N : ℤ → Course ε M (-(L^40))} {N' : I → ℤ → Course ε M (-(L^40))}
    (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hC : 0 ≤ C) (hf : 0 < f)
    (he : ∀ k N, FirstEstimates w σ L P f C k N (F k N))
    (hsub : ∀ k N N', F k (N-N') = F k N - F k N')
    (hz : ∀ k N, 7/2 < |k| → extend (F k N) (-(L^40)) = 0)
    (htr : ∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) (-(L^40))))
    (hin : ∀ i, Summable (fun j => firstPrice w σ L P f (G.freq j) (N' i j - N j)))
    (ht : Tendsto (fun i => ∑' j, firstPrice w σ L P f (G.freq j) (N' i j - N j)) l (𝓝 0))
    (a b : ℕ) :
    TendstoUniformlyOn (fun i (z : ℝ × ℝ) =>
      partialSlice G (boundary G F (N' i)) a b z.1 z.2)
      (fun z => partialSlice G (boundary G F N) a b z.1 z.2) l (univ ×ˢ domain ε) := by
  obtain ⟨_,_,hl⟩ := ev_cont_first w σ G.freq hL hM hp hC hf he hsub hz htr hin ht
  obtain ⟨x,x',hx,hx',hconv⟩ := hl b
  exact (boundary_cut G N hz).partial_limit w (B := x) (P := x')
    (fun i => boundary_cut G (N' i) hz) hx hx' le_rfl (hconv a).2

end GsqgSingular.WeightedStep

