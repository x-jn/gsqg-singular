/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphResponse

@[expose] public section

/-!
# All initial derivative orders for a variable source

An additive linear selector permits estimation of the difference
of two chosen solutions at any prescribed initial order. The carrier
is the same in both graphs and cancels before the estimate.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Band (density)
open Filter
open scoped Topology

variable (p : Scale) {G : Grid} {α ε ρ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (W : StripProfile α ε φ) (σ : Band.Scales (α-1) ρ ε)
    [IsProbabilityMeasure (density φ)]
    {F : p.Modes (domain ε) M}

def initial (z : p.Layer G ε M) : Point → ℝ :=
  Estimates.rescale (Time.shifted p.T (Time.column p.duration.le z 0)) (-p.T) p.l

def InitialDependence {X : Type*} [TopologicalSpace X]
    (w : p.Layer G ε M) (z : X → p.Layer G ε M) : Prop :=
  ∀ (n : ℕ) (x : X) (δ : ℝ), 0 < δ → ∀ᶠ y in 𝓝 x,
    Estimates.Bounded (Estimates.domain ε) n δ
      (p.initial (w+z y) - p.initial (w+z x))

theorem initial_delta (w z z' : p.Layer G ε M) :
    EqOn (p.initial (w+z) - p.initial (w+z')) (p.initial (z-z')) (Estimates.domain ε) := by
  intro x hx
  let t : p.J := ⟨0,left_mem_Icc.mpr p.duration.le⟩
  let y : domain ε :=
    ⟨x.2,bands_eq_domain ε ▸ (show x.2 ∈ bands ε from hx.2)⟩
  have he := Time.column_add p.duration.le (z-z') (w+z') t (p.l*x.1) y
  rw [show z-z'+(w+z') = w+z by abel] at he
  simp only [Pi.sub_apply,initial,Estimates.rescale,Time.shifted,
    Function.comp_apply,Time.event,neg_add_cancel]
  exact sub_eq_iff_eq_add.mpr he

variable (hsub : ∀ k f g, F k (f-g) = F k f - F k g)
    (h₀ : ∀ k N, 7/2 < |k| → WeightedStep.extend (F k N) (-p.T) = 0)
    (hs : ∀ n k N, SmoothTrace W (firstTraceCost W σ n) n
      (WeightedStep.extend (F k N) (-p.T)))
    (hr : p.r * p.L^5 ≤ 1)

include hsub h₀ hs hr in
theorem initial_difference (w : p.Layer G ε M)
    {z z' u u' : p.Layer G ε M}
    (hz : ∀ i, p.mode z i = F (G.freq i) (p.mode u i))
    (hz' : ∀ i, p.mode z' i = F (G.freq i) (p.mode u' i))
    (n : ℕ) :
    Estimates.Bounded (Estimates.domain ε) n
      ((2*(1+p.l))^n * (tracePrice W σ n * (p.upperCost M (Real.sqrt 2) * ‖z-z'‖)))
      (p.initial (w+z) - p.initial (w+z')) := by
  have hf (i : ℤ) : p.mode (z-z') i = F (G.freq i) (p.mode (u-u') i) := by
    rw [p.mode_sub,p.mode_sub,hsub,hz,hz']
  have hm := p.mass_le (energyMap W σ M) (Real.sqrt_nonneg _) (dominated_energy W σ M) (z-z')
  obtain ⟨g,hg,hS,hB⟩ := p.trace_response W σ h₀ hs hf hr hm n
  exact (hg.bound W.width W.thin p.freq hS hB).congr (p.initial_delta w z z')

include hsub h₀ hs hr in
theorem initial_continuous {X : Type*} [TopologicalSpace X]
    (w : p.Layer G ε M) {z u : X → p.Layer G ε M} (hc : Continuous z)
    (hz : ∀ x i, p.mode (z x) i = F (G.freq i) (p.mode (u x) i))
    (n : ℕ) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, Estimates.Bounded (Estimates.domain ε) n δ
      (p.initial (w+z y) - p.initial (w+z x)) := by
  have ht := (((((hc.tendsto x).sub (tendsto_const_nhds (x := z x))).norm.const_mul
    (p.upperCost M (Real.sqrt 2))).const_mul (tracePrice W σ n)).const_mul ((2*(1+p.l))^n))
  rw [sub_self,norm_zero,mul_zero,mul_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with y hy
  exact (p.initial_difference W σ hsub h₀ hs hr w (hz y) (hz x) n).enlarge (le_of_lt hy)

end GsqgSingular.FirstGraph.Scale
