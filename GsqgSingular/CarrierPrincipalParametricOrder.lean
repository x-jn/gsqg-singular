/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalOrder
public import GsqgSingular.LateGraphParametric

@[expose] public section

/-!
# Restricting a family before the initial prediction

Restriction of the vertical derivative order preserves the parity of
the mode and its time derivative. Both restricted paths stay continuous
after extending each interval to the common clock.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
namespace GsqgSingular.Carrier.Principal
open Set Horizontal Horizontal.VerticalJet LateGraph LateIteration Propagator
open scoped ComplexConjugate

variable {ε α L E a R : ℝ} {φ : ℝ → ℝ} {n m : ℕ}
  {T : Type*} [TopologicalSpace T] {I : Type*} [TopologicalSpace I]
  {D : I → Motion L E}

theorem down_reflection (h : 0+n ≤ m) {U : C(T, Jet (domain ε) m)}
    (hr : ∀ t, ∀ y ∈ domain ε, value 0 (U t) (-y) = -conj (value 0 (U t) y)) :
    ∀ t, ∀ y ∈ domain ε, value 0 (down h U t) (-y) = -conj (value 0 (down h U t) y) := by
  intro t y hy
  rw [down_apply,down_value,hr t y hy]

theorem down_rate_reflection (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (h : 0+n ≤ m) {l B : C(T, ℝ)} {U : C(T, Jet (domain ε) m)}
    (hr : ∀ t, ∀ y ∈ domain ε, value 0 (rate w l B U t) (-y) =
      -conj (value 0 (rate w l B U t) y)) :
    ∀ t, ∀ y ∈ domain ε, value 0 (rate w l B (down h U) t) (-y) =
      -conj (value 0 (rate w l B (down h U) t) y) := by
  rw [←down_rate w σ]
  exact down_reflection h hr

theorem down_continuous (h : 0+n ≤ m) [CompactSpace T]
    {U : I → C(T, Jet (domain ε) m)} (hu : Continuous U) :
    Continuous (fun i => down h (U i)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have he : Continuous (fun z : I × T => U z.1 z.2) :=
    (hu.comp continuous_fst).eval continuous_snd
  exact (derivativeCLM (domain ε) m h).continuous.comp he

theorem down_comp (h : 0+n ≤ m) {S : Type*} [TopologicalSpace S]
    (U : C(T, Jet (domain ε) m)) (f : C(S,T)) :
    (down h U).comp f = down h (U.comp f) := rfl

theorem parametric_down (w : StripProfile α ε φ) (b c : ℕ) (h : 0+n ≤ m)
    (hD : Motion.Parametric D a)
    {U : ∀ i, C(Icc (D i).s (0:ℝ), Jet (domain ε) m)}
    (hu : Continuous (fun i => (U i).comp (clamp (Icc a 0) ((D i).clock α b c)))) :
    let J := Icc a (0:ℝ)
    let P := fun i => (D i).clock α b c
    let X := fun i => down h (U i)
    let Y := fun i => rate w (D i).scalePath (D i).shearPath (X i)
    Continuous (fun i => (X i).comp (clamp J (P i))) ∧
      Continuous (fun i => (Y i).comp (clamp J (P i))) := by
  intro J P X Y
  have hx : Continuous (fun i => (X i).comp (clamp J (P i))) :=
    down_continuous h (U := fun i => (U i).comp (clamp J (P i))) hu
  have hl : Continuous (fun i => (D i).scalePath.comp (clamp J (P i))) :=
    Motion.track_clock (P := P) (a := a) (fun i => (D i).lam)
      (fun i => (D i).scalePath) (fun _ _ => rfl) hD.scale
  have hb : Continuous (fun i => (D i).shearPath.comp (clamp J (P i))) :=
    Motion.track_clock (P := P) (a := a) (fun i => (D i).B)
      (fun i => (D i).shearPath) (fun _ _ => rfl) hD.shear
  refine ⟨hx,?_⟩
  have he : (fun i => (Y i).comp (clamp J (P i))) =
      (fun i => rate w ((D i).scalePath.comp (clamp J (P i)))
        ((D i).shearPath.comp (clamp J (P i))) ((X i).comp (clamp J (P i)))) := by
    funext i
    exact rate_comp w (D i).scalePath (D i).shearPath (X i) (clamp J (P i))
  rw [he]
  exact rate_continuous w hl hb hx

end GsqgSingular.Carrier.Principal
