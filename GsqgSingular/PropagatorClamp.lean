module

public import GsqgSingular.PropagatorPrincipalContinuity

@[expose] public section

/-! # Continuous families of the principal graph on a fixed clock -/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal.VerticalJet
open Band (Scales density Space)
open Hyperplane (Schedule FullGraph principalProjection growing modeTerminal graphMap)
open scoped RealInnerProductSpace Topology

variable {a s : ℝ}

def timeClamp (hs : s ≤ 0) : C(Icc a 0,Icc s 0) :=
  ⟨fun t => projIcc s 0 hs t,continuous_projIcc.comp continuous_subtypeVal⟩

theorem timeClamp_val (hs : s ≤ 0) (t : Icc a 0) :
    (timeClamp hs t).val = max s t.val := by
  change (projIcc s 0 hs t.val).val = _
  rw [coe_projIcc,min_eq_right t.property.2]

namespace StripProfile

variable {α ε R l μ z r₀ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) {X : ℝ → FullGraph (density φ)}

theorem clamp_eq_bundle (hs : s ≤ 0) (U : C(Icc s 0,Jet (domain ε) M))
    (he : ∀ t, w.embed M (U t) = X t)
    {Y : ℝ → Jet (domain ε) M} (hy : ContinuousOn Y (Icc s 0))
    (hY : ∀ t ∈ Icc s 0, w.embed M (Y t) = X t) :
    U.comp (timeClamp (a := a) hs) = bundle (extendLeft_continuousOn hy) := by
  apply ContinuousMap.ext
  intro t
  apply w.embed_injective M
  change w.embed M (U (timeClamp hs t)) = w.embed M (Y (max s t.val))
  rw [he,timeClamp_val,hY _ ⟨le_max_left _ _,max_le hs t.property.2⟩]

variable [IsProbabilityMeasure (density φ)]
    (σ : Scales (α-1) R ε) {x y : Space (density φ)}
    {I : Type*} [TopologicalSpace I] {s' d' : I → ℝ}
    (S : ∀ i, Schedule (s' i) 0 (d' i))
    (U : ∀ i, C(Icc (s' i) 0,Jet (domain ε) M))
    {X' : I → ℝ → FullGraph (density φ)}

theorem principal_continuous_clamp (hl : 0 < l) (hμ : 0 < μ) (hx : ⟪Band.e (density φ),x⟫ = 1)
    (hm : Band.Mode (density φ) (α-1) l 0 μ x y)
    (hs : ∀ i, s' i ∈ Icc a 0) (hu : Continuous s')
    (hlam : ∀ i, TendstoUniformlyOn (fun j => extendLeft (s' j) (S j).lam)
      (extendLeft (s' i) (S i).lam) (𝓝 i) (Icc a 0))
    (hshear : ∀ i, TendstoUniformlyOn (fun j => extendLeft (s' j) (S j).shear)
      (extendLeft (s' i) (S i).shear) (𝓝 i) (Icc a 0))
    (hX : ∀ i, (S i).GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
      (modeTerminal x y) (graphMap σ w.bump.profile (z • growing x y)) r₀ (X' i))
    (he : ∀ i t, w.embed M (U i t) = X' i t) :
    Continuous (fun i => (U i).comp (timeClamp (a := a) (hs i).2)) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  obtain ⟨V,V',hv,hv',hV,hV',ht,_⟩ := w.ev_cont_wave σ (S i) S hl hμ hx hm
    (hs i) hs (hlam i) (hshear i) (hu.tendsto i) (hX i) hX M
  have hb := bundle_tendsto (extendLeft_continuousOn hv.continuousOn)
    (fun j => extendLeft_continuousOn (hv' j).continuousOn) ht
  rw [← w.clamp_eq_bundle (hs i).2 (U i) (he i) hv.continuousOn hV] at hb
  exact hb.congr' (.of_forall fun j =>
    (w.clamp_eq_bundle (hs j).2 (U j) (he j) (hv' j).continuousOn (hV' j)).symm)

end StripProfile
end GsqgSingular.Propagator
