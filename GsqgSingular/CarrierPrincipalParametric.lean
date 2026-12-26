/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalContinuity
public import GsqgSingular.LateGraphParametric

@[expose] public section

/-!
# Continuous principal families selected by a single frozen mode

The input has the quantifiers of the principal projection choice. No
continuity of the witnesses is assumed. Every family of lifts of the
selected graph trajectories has continuous clamped coefficients.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1150000
set_option maxRecDepth 5000
namespace GsqgSingular.Carrier.Principal
open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph LateIteration Propagator
open Band (Scales density)
open Hyperplane (scaleQ scaleMu FullGraph principalProjection modeTerminal growing graphMap Tuned)
open FirstScale (duration)
open StripProfile (waveDegree)
open scoped ComplexConjugate RealInnerProductSpace ENNReal Topology

variable {I : Type*} [TopologicalSpace I] {L α ε R E c₀ z l : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ)
    (σ : Scales (α-1) R ε) {x y : Band.Space (density φ)}
    {D : I → Motion L E} {u : Jet (domain ε) m}

theorem parametric_continuous (hL : 1 ≤ L) (ht : Tuned (density φ) (α-1) R (scaleMu L) l)
    (hx : ⟪Band.e (density φ),x⟫ = 1) (hm : Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y)
    (hD : Motion.Parametric D (-(scaleQ L ^ 2))) (hs : Continuous (fun i => (D i).s))
    {X : I → ℝ → FullGraph (density φ)}
    {U : ∀ i, C(Icc (D i).s (0:ℝ), Jet (domain ε) m)}
    (hX : ∀ i, (D i).schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection x y) (modeTerminal x y)
      (graphMap σ w.bump.profile (z • growing x y)) ((L^78)⁻¹) (X i))
    (he : ∀ i t, w.embed m (U i t) = X i t) :
    ∀ (b c : ℕ) (G : Grid) (K : ℝ),
      let J := Icc (-(scaleQ L ^ 2)) (0:ℝ)
      let P := fun i => (D i).clock α b c
      let V := fun i => rate w (D i).scalePath (D i).shearPath (U i)
      Continuous (fun i => (U i).comp (clamp J (P i))) ∧
      Tracked J (Q := P) (fun i => ell G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
      Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
      Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (V i)) :=
  moving_continuous w σ (A := D) (X := X) (z := z) U
    (ht.pos σ w.bump.profile) (zero_lt_one.trans_le hL) hx hm hs hD.scale hD.shear hX he

/-- Pointwise selection plus continuity in the common coefficient spaces. -/
theorem parametric (hL : 1 ≤ L) (ht : Tuned (density φ) (α-1) R (scaleMu L) l)
    (hx : ⟪Band.e (density φ),x⟫ = 1) (hm : Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y)
    (hX : ∀ A : Motion L E, A.f = l → A.c₀ = c₀ →
      let g := graphMap σ w.bump.profile (z • growing x y)
      ∃ X : ℝ → FullGraph (density φ),
        A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
          (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) X ∧
        (∀ V, A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
          (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) V →
            EqOn V X (Icc A.s 0)) ∧ Lifted w A u X)
    (hf : ∀ i, (D i).f = l) (hc : ∀ i, (D i).c₀ = c₀)
    (hD : Motion.Parametric D (-(scaleQ L ^ 2))) (hs : Continuous (fun i => (D i).s)) :
    ∃ (X : I → ℝ → FullGraph (density φ))
      (U : ∀ i, C(Icc (D i).s (0:ℝ), Jet (domain ε) m)),
    (∀ i,
      let A := D i
      let g := graphMap σ w.bump.profile (z • growing x y)
      A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) (X i) ∧
      (∀ V, A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) V →
          EqOn V (X i) (Icc A.s 0)) ∧
      (∀ t, w.embed m (U i t) = X i t) ∧
      (∀ t, ∀ y ∈ domain ε, value 0 (U i t) (-y) = -conj (value 0 (U i t) y)) ∧
      (∀ t, ∀ y ∈ domain ε, value 0 (rate w A.scalePath A.shearPath (U i) t) (-y) =
        -conj (value 0 (rate w A.scalePath A.shearPath (U i) t) y)) ∧
      (∀ t : Icc A.s (0:ℝ), (t:ℝ) ≤ -2 * duration A.c₀ A.f L →
        ‖U i t‖ ≤ scaleQ L ^ waveDegree α m ⌈E⌉₊ *
          Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹) (-2 * duration A.c₀ A.f L)) ∧
      ∀ b c : ℕ, InTime (A.clock α b c) (waveDegree α m ⌈E⌉₊) u (U i) ∧
        (A.clock α b c).TimeDeriv (U i) (rate w A.scalePath A.shearPath (U i))) ∧
    ∀ (b c : ℕ) (G : Grid) (K : ℝ),
      let J := Icc (-(scaleQ L ^ 2)) (0:ℝ)
      let P := fun i => (D i).clock α b c
      let V := fun i => rate w (D i).scalePath (D i).shearPath (U i)
      Continuous (fun i => (U i).comp (clamp J (P i))) ∧
      Tracked J (Q := P) (fun i => ell G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
      Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
      Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (V i)) := by
  classical
  choose X hG hq hV using fun i => hX (D i) (hf i) (hc i)
  unfold Lifted at hV
  choose U hU using hV
  refine ⟨X,U,fun i => ⟨hG i,hq i,hU i⟩,?_⟩
  exact parametric_continuous w σ hL ht hx hm hD hs
    (X := X) (U := U) (z := z) hG (fun i => (hU i).1)

end GsqgSingular.Carrier.Principal
