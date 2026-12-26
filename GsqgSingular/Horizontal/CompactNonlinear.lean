/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeAllowance
public import GsqgSingular.Horizontal.LatticeConvergence
public import GsqgSingular.Horizontal.LatticeFreeVariation
public import GsqgSingular.Horizontal.LatticePeriodicFree
public import GsqgSingular.Horizontal.LatticeProduct
public import GsqgSingular.Horizontal.LatticeTail
public import GsqgSingular.Horizontal.LatticeTransport

@[expose] public section

/-!
# Total-order graph potentials on the horizontal lattice

For a signed two-band profile the full-plane and periodic increments
are analytic on the same path spaces. One choice of constants works for
every lattice spacing, every exponential cap including infinity, all
time weights, and every sufficiently long physical period.

* `CompactPair` records the exact physical increments and linearizations.
* `Expansion.Local` gives the estimates with two independent time weights,
  also after one horizontal derivative.
* `periodic_free`, `cut_free` and `Variation.free` retain a specified free
  input in both supremum and profile-weighted L² norms.
* `Strong.coordinate` and `Strong.weighted` use higher-order bounds on
  the other inputs.
* `Gap.truncated` and `Gap.strong_sum` apply directly to the expansions.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1250000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphLevel
open GraphLevel.ErrorMode (periodicShear periodicBlockIntegral)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {W : Weights T} {m : ℕ} {α ε B b : ℝ} {φ : ℝ → ℝ}

/-- The two families cover all caps, and their horizontal Fourier
symbols at the origin include the zero frequency. -/
structure CompactPair (α ε L δ : ℝ) (φ : ℝ → ℝ) (C : ℝ)
    (F : Expansion G W (domain ε) m B 8)
    (H : Expansion G W (domain ε) m b 8) : Prop where
  full_local : F.Local
  periodic_local : H.Local
  physical : ∀ K : ℝ≥0∞, PeriodicPair α L δ (signedDensity φ) C
    (F.series K).sum (H.series K).sum
  linear : ∀ (K : ℝ≥0∞) (u : Space G K W (domain ε) m) (j : ℤ) (t : T) (y : domain ε),
    let a := value 0 (coeff u j t)
    let p := fun z => (signedDensity φ z : ℂ) * a z
    coord (domain ε) m 0 (coeff (fderiv ℂ (F.series K).sum 0 u) j t) y =
      GraphKernel.frozen α φ (W.ω t * G.freq j) a y ∧
    coord (domain ε) m 0 (coeff (fderiv ℂ (H.series K).sum 0 u) j t) y =
      -periodicShear α L δ φ y * a y +
        periodicBlockIntegral α L δ (W.ω t * G.freq j) y p

variable [FirstCountableTopology T]

/-- Uniform bounds for both true kernels, obtained from the smooth
bump without assuming the existence of their Taylor coefficients. -/
theorem compact_graph (ha : 1 < α) (hb : α < 2) (hφ : Band.Bump ε φ)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m) :
    ∃ B D C : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ C ∧
      ∀ L δ : ℝ, 0 < δ → 64 < L → δ*L = 2*Real.pi →
      ∀ (G : Grid) (W : Weights T), (∀ t, W.w t ≤ 1) →
      ∃ (F : Expansion G W (domain ε) m B 8)
        (H : Expansion G W (domain ε) m (B + D * L^(1-α)) 8),
        CompactPair α ε L δ φ C F H := by
  obtain ⟨Q,hQ⟩ := KernelData.paired_jet hφ m
  have hq := (hQ.profile (Nat.zero_le m)).nonneg
  have hc := errorSize_nonneg ha hb
  have hα := sub_pos.mpr ha
  let B := (m+1 : ℝ) * GraphKernel.greenConstant α * Q *
    ∫ z, GraphKernel.majorant α z ∂GraphKernel.strip
  let D := (m+1 : ℝ) * Q * errorSize α *
    (6 * 2 * (1 + 1/(α-1)) / (2:ℝ)^(1-α))
  refine ⟨B,D,ErrorMode.Family.lipschitzCost m α Q (1/32),?_,?_,?_,?_⟩
  · have hg := GraphKernel.greenConstant_pos ha hb
    exact mul_nonneg (by positivity) (integral_nonneg (GraphKernel.majorant_nonneg _))
  · unfold D
    positivity
  · unfold ErrorMode.Family.lipschitzCost Series.majorant
    exact tsum_nonneg fun _ => by positivity
  intro L δ hd hL hs G W hw
  let P := ErrorMode.fromProfile ⟨ha,hb,hd,hL,hs⟩ he he' hm hQ
  have hP : P.operatorCost = D * L^(1-α) := P.operatorCost_formula
  rw [← hP]
  let F := graph G W P.toKernelData.full hw
  let H := periodicGraph G W P hw
  refine ⟨F,H,graph_local G W P.toKernelData.full hw,
    Capped.periodic_local P hw G,?_,?_⟩
  · intro K
    exact periodic_pair P hw G K rfl rfl
  · intro K u j t y a p
    exact ⟨graph_frozen P.toKernelData.full hw hφ rfl rfl rfl u j t y,
      periodic_frozen P hw hφ rfl rfl u j t y⟩

end GsqgSingular.Horizontal.Capped
