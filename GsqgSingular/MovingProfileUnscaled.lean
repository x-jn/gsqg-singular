/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJoin
public import GsqgSingular.MovingProfileMotion
public import GsqgSingular.TrialChoiceLater

@[expose] public section

/-!
# The common trial and observation interfaces

The trial matrix and the derivative in the moving profile estimates
are definitionally equal. The same glued profile supplies the
regularity and continuity for the trial and the full-prefix motion
bound for the physical comparison.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain TrialInitial StripMollify TrialChoice
open LayerScale (Growth)
open TrialUpdate (Trials)
open Causal.Observed (cutoff)
open RecoveryEnergy (Matched)
open RecoveryEnergy.Geometry (Motion)

variable {α b A a c C c' C' S m first : ℝ} {i n : ℕ} {U V W : Path} {J H' : ℕ → ℝ}
  {P : Type*} [TopologicalSpace P]

theorem central_eq (α b : ℝ) (i : ℕ) (W : Path) :
    central α b i W = matrix α (L b i) W := rfl

theorem central_wave (α b f : ℝ) (i : ℕ) (W : Path) :
    (⟨f,central α b i W,0⟩ : Wave) = wave α (L b i) f W := rfl

theorem unscaled (hs : ∀ t ∈ Icc 0 (T b), Slice (W t))
    (h₉ : Bounded 9 (W 0) J)
    (hc : Continuous fun z : Icc (0:ℝ) (T b) × Point => W z.1.val z.2)
    (hr : ∀ t ∈ Icc 0 (T b), ContDiff ℝ (4:ℕ) (W t))
    (hA : ∀ t ∈ Icc 0 (T b), ∀ z, ‖fderiv ℝ (W t) z‖ ≤ A) :
    Unscaled b A J W :=
  ⟨hs _ (left_mem_Icc.mpr (T_pos b).le),h₉,uncurry_of_section hc,hr,
    fun t ht => (hs t ht).range,
    fun t ht z hz => (hs t ht).plateau z (by linarith),
    fun t ht z hz => (hs t ht).vanish z (by linarith),hA⟩

theorem splice_unscaled (ha : 0 ≤ a)
    (h₁ : ∀ t ∈ Icc 0 a, Slice (U t))
    (h₂ : ∀ t ∈ Icc a (T b), Slice (V t))
    (h₉ : Bounded 9 (U 0) J)
    (hc : Continuous fun z : Icc (0:ℝ) (T b) × Point => splice a U V z.1.val z.2)
    (hr : ∀ t ∈ Icc 0 a, ContDiff ℝ (4:ℕ) (U t))
    (hr' : ∀ t ∈ Icc a (T b), ContDiff ℝ (4:ℕ) (V t))
    (hA : ∀ t ∈ Icc 0 a, ∀ z, ‖fderiv ℝ (U t) z‖ ≤ A)
    (hA' : ∀ t ∈ Icc a (T b), ∀ z, ‖fderiv ℝ (V t) z‖ ≤ A) :
    Unscaled b A J (splice a U V) := by
  refine unscaled (splice_prop (Q := fun _ f => Slice f) h₁ h₂) ?_ hc
    (splice_prop (Q := fun _ f => ContDiff ℝ (4:ℕ) f) hr hr')
    (splice_prop (Q := fun _ f => ∀ z, ‖fderiv ℝ f z‖ ≤ A) hA hA')
  rwa [splice_left a U V (left_mem_Icc.mpr ha)]

theorem splice_high (ha : 0 ≤ a) (hH : High (L b i) H' J (U 0)) :
    High (L b i) H' J (splice a U V 0) := by
  rwa [splice_left a U V (left_mem_Icc.mpr ha)]

theorem family_central (ha : 1 < α) (hu : α < 2)
    (hd : OldField.small ≤ cutoff α b i) {W : P → Path}
    (hc : Joint (T b) W) (hW : ∀ p, Unscaled b A J (W p)) :
    Continuous fun x : P × Icc (0:ℝ) (T b) => central α b i (W x.1) x.2 :=
  center_continuous (W := fun x : P × Icc (0:ℝ) (T b) => W x.1 x.2)
    (A := 1) ha hu hd
    (fun x => uniform_of_range (((hW x.1).smooth _ x.2.property).of_le (by norm_num))
      ((hW x.1).unit _ x.2.property))
    (fun x => core_of_plateau ((hW x.1).core _ x.2.property)) hc

theorem row_motion (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c C c' C' m S A : ℝ} {n : ℕ} {Ω : ℕ → Schauder.Window}
      {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path} {J : ℕ → ℝ},
      0 < first → S ∈ Icc 0 (T b) → Growth b c' C' n (lengths y) →
      Matched n z y → Placed m J n z W →
      (∀ i < n, Unscaled b A J (W i)) → (∀ i < n, Swept α b i (y i) (W i)) →
      ∀ i < n, Motion z y i (W i) S := by
  filter_upwards [motion ha hu] with b hb
  intro first c C c' C' m S A n Ω z y W J hf hS hg hm hp hw hd i hi
  exact hb hf hS hg hm hp i hi (hw i hi).smooth (hw i hi).unit (hw i hi).core (hd i hi)

end GsqgSingular.MovingProfile
end
