module

public import GsqgSingular.PropagatorNormalPath
public import GsqgSingular.PropagatorTerminal

@[expose] public section

/-! # Convergence of every finite jet of the selected initial line

The scalar can be recovered from the graph Hilbert norm alone. One
differentiates only the backward normal, whose terminal value has
uniform representatives of every order. The source need not converge
in any additional jet norm.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density)
open Hyperplane (Schedule FullGraph Graph Choice graphMap graphFlat)
open scoped Topology ComplexInnerProductSpace

variable {I : Type*} {l : Filter I}

theorem line_coeff_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} {x' y' : I → E} {c : ℂ} {c' : I → ℂ}
    (hy : Tendsto y' l (𝓝 y)) (hne : y ≠ 0)
    (hx : Tendsto x' l (𝓝 x)) (he : x = c • y) (he' : ∀ i, x' i = c' i • y' i) :
    Tendsto c' l (𝓝 c) := by
  have hn : ⟪y,y⟫ ≠ 0 := inner_self_ne_zero.mpr hne
  have h₁ := hy.inner (𝕜 := ℂ) hx
  have h₂ := hy.inner (𝕜 := ℂ) hy
  have h := h₁.div h₂ hn
  rw [he,inner_smul_right,mul_div_cancel_right₀ _ hn] at h
  refine h.congr' ?_
  filter_upwards [h₂.eventually_ne hn] with i hi
  rw [Pi.div_apply,he' i,inner_smul_right,mul_div_cancel_right₀ _ hi]

namespace StripProfile

variable {ε α R a b s d k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ)
    (σ : Scales (α-1) R ε) (S : Schedule s b d)
    {s' d' : I → ℝ} (S' : ∀ i, Schedule (s' i) b (d' i))

theorem initial_tendsto
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b) (hk : 0 ≤ k)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc a b))
    (hu : Tendsto s' l (𝓝 s)) {Y : Graph (density φ)} {y : Jet (domain ε) M}
    (hy : w.embed M y = graphMap σ w.bump.profile Y) (hY : Y ≠ 0)
    {x : Jet (domain ε) M} {x' : I → Jet (domain ε) M}
    (hline : ∃ c : ℂ, w.embed M x = c • graphFlat σ w.bump.profile
      (S.normalGraph σ w.bump.profile hk Y s))
    (hline' : ∀ i, ∃ c : ℂ, w.embed M (x' i) = c • graphFlat σ w.bump.profile
      ((S' i).normalGraph σ w.bump.profile hk Y (s' i)))
    (hx : Tendsto (fun i => w.embed M (x' i)) l (𝓝 (w.embed M x))) :
    Tendsto x' l (𝓝 x) := by
  obtain ⟨c,hc⟩ := hline
  choose c' hc' using hline'
  let Z := w.normalInitial S hs hk y
  let Z' (i : I) := w.normalInitial (S' i) (hs' i) hk y
  have hZ : Tendsto Z' l (𝓝 Z) := w.normalInitial_tendsto S S' hs hs' hk (fun _ => hk)
    hlam hshear tendsto_const_nhds hu tendsto_const_nhds
  have hZ₀ : w.embed M Z ≠ 0 := w.normalInitial_nonzero S σ hs hk hy hY
  have he : w.embed M x = c • w.embed M Z := by
    unfold Z
    rw [w.normalInitial_embed S σ hs hk hy,hc]
  have he' (i : I) : w.embed M (x' i) = c' i • w.embed M (Z' i) := by
    unfold Z'
    rw [w.normalInitial_embed (S' i) σ (hs' i) hk hy,hc']
  have ht := line_coeff_tendsto (((w.embed M).continuous.tendsto Z).comp hZ) hZ₀ hx he he'
  have hr := ht.smul hZ
  rw [show c • Z = x from w.embed_injective M (by rw [map_smul,he])] at hr
  exact hr.congr' (Eventually.of_forall fun i => w.embed_injective M (by
    rw [map_smul,he']))

theorem initial_lift_tendsto (M : ℕ)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b) (hk : 0 ≤ k)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc a b))
    (hu : Tendsto s' l (𝓝 s)) {Y : Graph (density φ)} {κ h : ℝ}
    {P : Graph (density φ) →L[ℝ] Graph (density φ)}
    (hκ : 0 < κ) (hw : Choice (density φ) (α-1) κ h P Y)
    {X : FullGraph (density φ)} {X' : I → FullGraph (density φ)}
    (hline : ∃ c : ℂ, X = c • graphFlat σ w.bump.profile (S.normalGraph σ w.bump.profile hk Y s))
    (hline' : ∀ i, ∃ c : ℂ, X' i = c • graphFlat σ w.bump.profile
      ((S' i).normalGraph σ w.bump.profile hk Y (s' i)))
    (hx : Tendsto X' l (𝓝 X)) :
    ∃ (x : Jet (domain ε) M) (x' : I → Jet (domain ε) M),
      w.embed M x = X ∧ (∀ i, w.embed M (x' i) = X' i) ∧ Tendsto x' l (𝓝 x) := by
  obtain ⟨_,_,ht⟩ := w.terminal_trace σ M
  obtain ⟨y,hy,_⟩ := ht hκ hw
  obtain ⟨c,hc⟩ := hline
  choose c' hc' using hline'
  let x := c • w.normalInitial S hs hk y
  let x' (i : I) := c' i • w.normalInitial (S' i) (hs' i) hk y
  have he : w.embed M x = X := by
    unfold x
    rw [map_smul,w.normalInitial_embed S σ hs hk hy,hc]
  have he' (i : I) : w.embed M (x' i) = X' i := by
    unfold x'
    rw [map_smul,w.normalInitial_embed (S' i) σ (hs' i) hk hy,hc']
  refine ⟨x,x',he,he',w.initial_tendsto σ S S' hs hs' hk hlam hshear hu hy hw.nonzero
    ⟨c,he.trans hc⟩ (fun i => ⟨c' i,(he' i).trans (hc' i)⟩) ?_⟩
  simpa only [he,he'] using hx

end StripProfile
end GsqgSingular.Propagator
