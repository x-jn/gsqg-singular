/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalMatch
public import GsqgSingular.CarrierPrincipalTracked
public import GsqgSingular.PropagatorClamp

@[expose] public section

/-!
# Dependence of the pair and its primitive rate on the moving schedule
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 880000
namespace GsqgSingular.Carrier.Principal
open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph LateIteration Propagator
open Band (Scales density)
open Hyperplane (scaleQ scaleMu FullGraph principalProjection modeTerminal growing graphMap)
open scoped ComplexConjugate RealInnerProductSpace ENNReal Topology

variable {I : Type*} [TopologicalSpace I] {a : ℝ} {s : I → ℝ}

theorem clock_continuous (hs : ∀ i, s i ≤ 0) {f : I → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc (s i) 0))
    (h : ∀ i, TendstoUniformlyOn (fun j => extendLeft (s j) (f j))
      (extendLeft (s i) (f i)) (𝓝 i) (Icc a 0)) :
    Continuous (fun i => (Propagator.bundle (hc i)).comp (timeClamp (a := a) (hs i))) := by
  have he (i) : (Propagator.bundle (hc i)).comp (timeClamp (a := a) (hs i)) =
      Propagator.bundle (extendLeft_continuousOn (hc i)) := by
    apply ContinuousMap.ext
    intro t
    change f i (timeClamp (a := a) (hs i) t).val = f i (max (s i) t.val)
    rw [timeClamp_val]
  simp_rw [he]

  exact continuous_iff_continuousAt.mpr fun i =>
    bundle_tendsto (extendLeft_continuousOn (hc i))
      (fun j => extendLeft_continuousOn (hc j)) (h i)

variable {L α ε R E K z l : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ)
    (σ : Scales (α-1) R ε) {x y : Band.Space (density φ)}
    {A : I → Motion L E} {X : I → ℝ → FullGraph (density φ)}
    (U : ∀ i, C(Icc (A i).s (0:ℝ), Jet (domain ε) m))

theorem moving_continuous (hl : 0 < l) (hL : 0 < L)
    (hx : ⟪Band.e (density φ),x⟫ = 1) (hm : Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y)
    (hs : Continuous (fun i => (A i).s))
    (hlam : ∀ i, TendstoUniformlyOn (fun j => extendLeft (A j).s (A j).lam)
      (extendLeft (A i).s (A i).lam) (𝓝 i) (Icc (-(scaleQ L ^ 2)) 0))
    (hB : ∀ i, TendstoUniformlyOn (fun j => extendLeft (A j).s (A j).B)
      (extendLeft (A i).s (A i).B) (𝓝 i) (Icc (-(scaleQ L ^ 2)) 0))
    (hX : ∀ i, (A i).schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection x y) (modeTerminal x y)
      (graphMap σ w.bump.profile (z • growing x y)) ((L^78)⁻¹) (X i))
    (he : ∀ i t, w.embed m (U i t) = X i t) :

    ∀ (b c : ℕ) (G : Grid) (K : ℝ),
      let J := Icc (-(scaleQ L ^ 2)) (0:ℝ)
      let P := fun i => (A i).clock α b c
      let V := fun i => rate w (A i).scalePath (A i).shearPath (U i)
      Continuous (fun i => (U i).comp (clamp J (P i))) ∧
      Tracked J (Q := P) (fun i => ell G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
      Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
      Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (V i)) := by
  intro b c G K J P V
  have hb (i : I) : (A i).s ∈ J := ⟨(A i).start,(A i).negative.le⟩
  have hμ : 0 < scaleMu L := by unfold scaleMu; positivity
  have hu : Continuous (fun i => (U i).comp (clamp J (P i))) :=
    w.principal_continuous_clamp σ (s' := fun i => (A i).s) (X' := X) (z := z)
      (fun i => (A i).schedule) U hl hμ hx hm hb hs hlam hB hX he
  have h₁ : Continuous (fun i => (A i).scalePath.comp (clamp J (P i))) :=
    clock_continuous (s := fun i => (A i).s) (f := fun i => (A i).lam)
      (fun i => (hb i).2) (fun i => (A i).schedule.cont_lam) hlam
  have h₂ : Continuous (fun i => (A i).shearPath.comp (clamp J (P i))) :=
    clock_continuous (s := fun i => (A i).s) (f := fun i => (A i).B)
      (fun i => (hb i).2) (fun i => (A i).schedule.cont_shear) hB

  exact ⟨hu, tracked_ell w.width w.thin G J K (Q := P) (U := U) hu,
    tracked_primitive w.width w.thin G J K (Q := P) (U := U) hu,
    tracked_velocity w.width w.thin G J K w (Q := P) (U := U)
      (l := fun i => (A i).scalePath) (B := fun i => (A i).shearPath) h₁ h₂ hu⟩

end GsqgSingular.Carrier.Principal
