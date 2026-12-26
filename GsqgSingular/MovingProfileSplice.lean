/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileTests
public import GsqgSingular.MovingProfileUnscaled

@[expose] public section

/-!
# The whole scalar before mollification

The left and right traces agree on the plane. Low-order and diagonal
higher-order bounds are inherited from the same left path.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget TimeChange
open OldField (strip)
open GraphLevel (signedDensity scalarPath Admissible Event)
open TrialInitial (Bounded High)
open TrialChoice (Unscaled)
open StripMollify (Slice)
open Scales (T)

variable {α e D B : ℝ} {φ : ℝ → ℝ}

theorem splice_tests (ha : 1 < α) (hu : α < 2)
    (hp : Band.Bump e φ) (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|) (hD : 1 ≤ D) :
    ∀ᶠ l : ℝ in atTop, ∀ {b a f S M : ℝ} {J H : ℕ → ℝ} {v lam : ℝ → ℝ}
      {Z : Event → ℝ} {U V Wb : Path},
      let I := Icc a (T b)
      let W := splice a V U
      0 ≤ a → a < T b → 0 < f → Change a (T b) v → ContDiffOn ℝ 1 lam I →
      Admissible e I (signedDensity φ) Z → V a = U a →
      EqOn U (scalarPath (signedDensity φ) lam Z) I →
      (∀ t ∈ Icc 0 a, ∀ z, |V t z-Wb t z| ≤ epsilon l^2) →
      (∀ t ∈ Icc 0 a, ∀ z : Point, |z.1| ≤ radius α 20 l →
        |Wb t z-strip φ z| ≤ epsilon l^2) →
      globalPacket e D l a (T b) S f v lam Z →
      (∀ t ∈ Icc 0 a, Slice (V t)) → (∀ t ∈ I, Slice (U t)) →
      Bounded 9 (V 0) J → High l H J (V 0) →
      (Continuous fun z : Icc (0:ℝ) (T b) × Point => W z.1.val z.2) →
      (∀ t ∈ Icc 0 a, ContDiff ℝ (4:ℕ) (V t)) →
      (∀ t ∈ I, ContDiff ℝ (4:ℕ) (U t)) →
      6*B ≤ M → (∀ t ∈ Icc 0 a, ∀ z, ‖fderiv ℝ (V t) z‖ ≤ M) →
      Unscaled b M J W ∧ High l H J (W 0) ∧
      (∀ t ∈ Icc 0 (T b), clock (T b) v t ≤ -S →
        ∀ z : Point, |z.1| ≤ radius α 20 l → |W t z - strip φ z| ≤ (2+2*B)*epsilon l^2) ∧
      (∀ t ∈ I, ∀ X, size e lam Z t X (D*(epsilon l^2+amplitude l f (clock (T b) v t)))) := by
  filter_upwards [global_tests ha hu hp hB hb hL hD] with l h
  intro b a f S M J H v lam Z U V Wb I W ht hat hf hc hlam A hj hU
    h₁ h₂ hg hs₁ hs₂ h₉ hh hcont hr hr' hM hG
  have he := splice_left a V U
  obtain ⟨hgrad,hdiff,hsize⟩ := h hat hf hc hlam A he (splice_right hj (T b)) hU h₁ h₂ hg
  refine ⟨splice_unscaled ht hs₁ hs₂ h₉ hcont hr hr' hG
    (fun t hx z => (hgrad t hx z).trans hM),?_,hdiff,hsize⟩
  exact (congrArg (High l H J) (he (left_mem_Icc.mpr ht))).mpr hh

end GsqgSingular.MovingProfile
end
