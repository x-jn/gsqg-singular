/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyMargin
public import GsqgSingular.GlobalEnergyRecovery
public import GsqgSingular.TorusFlow
public import GsqgSingular.Rescale
public import GsqgSingular.Shift

@[expose] public section

/-!
# Comparison along the characteristics of an actual unforced solution

The initial scalar is a finite collection of exterior profiles plus a
distinguished layer, with an arbitrary constant subtracted. The model
uses the true velocity with only the local contribution of that layer
replaced. The exterior derivative estimate is inferred from plateau
separation and amplitude information in the original labels.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales UniformDecay

variable {α S a t b m β c z : ℝ} {f g : Field} {θ : Path} {u : Velocity}
    {ι : Type} {I : Finset ι} {F : ι → Field}

theorem velocity_smul (hu : α ≤ 2) (hf : SmoothPeriodic f) (a : ℝ) :
    Synthesis.velocity α (a • f) = a • Synthesis.velocity α f := by
  have ha := smul_reg hf a
  exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hu ha).continuous
    (continuous_const.smul (Synthesis.velocity_smooth hu hf).continuous)
    (Synthesis.velocity_periodic _ _) (fun x k =>
      congrArg (a • ·) (Synthesis.velocity_periodic α f x k))
    (Synthesis.velocity_law hu ha) (Rescale.velocity_smul a (Synthesis.velocity_law hu hf))

/-- The entire exterior and the distinguished component are transported
by one and the same velocity. Subtracting a constant has no effect. -/
theorem active_split (hu : α ≤ 2) (h : Solves α f S θ u)
    (hg : SmoothPeriodic g) (hF : ∀ k ∈ I, SmoothPeriodic (F k))
    (hinit : ∀ x, f x = ((∑ k ∈ I, F k x) + a * g x) - z) (ht : t ∈ Icc 0 S) :
    let q := TorusFlow.passive (TorusFlow.of_solves h) g
    let A := ∑ k ∈ I, TorusFlow.passive (TorusFlow.of_solves h) (F k) t
    active α a (Synthesis.velocity α A) (q t) = u t := by
  let q := TorusFlow.passive (TorusFlow.of_solves h) g
  let A := ∑ k ∈ I, TorusFlow.passive (TorusFlow.of_solves h) (F k) t
  have hr (k) (hk : k ∈ I) :=
    (TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth (hF _ hk)).slice ht
  have hA := sum_reg hr
  have hq := (TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth hg).slice ht
  have htot := add_reg hA (smul_reg hq a)
  have he : θ t = (fun x => (A + a • q t) x - z) := by
    rw [TorusFlow.active_eq h ht]
    funext x
    simpa only [A, q, TorusFlow.passive, Function.comp_apply, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hinit (TorusFlow.back (TorusFlow.of_solves h) t x)
  have hl := h.law t ht
  rw [he] at hl
  change active α a (Synthesis.velocity α A) (q t) = u t
  rw [active, ← velocity_smul hu hq a, ← velocity_sum_two hu hA (smul_reg hq a)]
  exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hu htot).continuous
    (EnergyUnique.velocity_slice h ht).continuous (Synthesis.velocity_periodic _ _)
    (h.velocityPeriodic _ ht) (Shift.velocity_sub_const htot.1.continuous
      (Synthesis.velocity_law hu htot) z) hl

theorem passive_equation (h : Solves α f S θ u) (hg : SmoothPeriodic g)
    (ht : t ∈ Icc 0 S) (x : Point) :
    let q := TorusFlow.passive (TorusFlow.of_solves h) g
    time S q t x + fderiv ℝ (q t) x (u t x) = 0 := by
  have he := TorusFlow.passive_transport (TorusFlow.of_solves h) h.velocitySmooth hg ht x
  exact add_eq_zero_iff_eq_neg.mpr (he.derivWithin (uniqueDiffOn_Icc h.positive t ht))

theorem square_replacement {X Y : VectorField} {O : Cut.Rotation} {L : ℝ}
    (he : active α a X f = Y) :
    Cut.modelVelocity α a X (PV.Convolution.mask L O) f g =
      Y - a • PV.Convolution.squareVelocity α L O f +
        a • PV.Convolution.squareVelocity α L O g := by
  rw [Cut.modelVelocity, Cut.compact_square, Cut.compact_square, ← he,
    active, smul_sub, add_sub_assoc]


/-- One true layer with arbitrary finite exterior family. The radii,
local axes and cutoff may change with time. The exterior amplitude
assumption tests label-space values of the initial fields, so it
requires no time derivative or spatial derivative of an exterior layer. -/
theorem passive_recovery (hα : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I : Finset ι} {F : ι → Field} {S z a b c β m : ℝ} {j : ℕ}
      {f g : Field} {θ : Path} {u : Velocity} {G r : Path}
      {d L : ℝ → ℝ} {O : ℝ → Cut.Rotation} {ρ μ : ℝ → ι → ℝ}
      (h : Solves α f S θ u),
      let q := TorusFlow.passive (TorusFlow.of_solves h) g
      let A := fun t k => TorusFlow.passive (TorusFlow.of_solves h) (F k) t
      SmoothPeriodic g → (∀ k ∈ I, SmoothPeriodic (F k)) →
      (∀ x, f x = ((∑ k ∈ I, F k x) + a * g x) - z) →
      0 ≤ a → 0 ≤ c → 40 ≤ b → prefactor α Cut.shape c ≤ b → 0 ≤ β → β+5 ≤ m → S ≤ T b →
      FiniteTime.ClassicalPath S G (time S G) →
      ContinuousOn d (Icc 0 S) → (∀ t ∈ Icc 0 S, 0 < d t) → (∀ t ∈ Icc 0 S, d t ≤ 1) →
      (∀ t ∈ Ioo 0 S, FinReg 6 (r t)) →
      (∀ t ∈ Ioo 0 S, 0 < L t) →
      (∀ t ∈ Ioo 0 S, ∀ y, PV.radius (O t y) = PV.radius y) →
      (∀ t ∈ Ioo 0 S, ∀ k ∈ I, d t ≤ ρ t k) →
      (∀ t ∈ Ioo 0 S, ∀ k ∈ I, 0 ≤ μ t k) →
      (∀ t ∈ Ioo 0 S, ∀ k ∈ I, ∀ x, |F k x| ≤ μ t k * ρ t k ^ α) →
      (∀ t ∈ Ioo 0 S, C * ∑ k ∈ I, μ t k ≤ c * H b j) →
      (∀ t ∈ Ioo 0 S, ∀ k ∈ I, ∀ x ∈ tsupport (q t - G t), ∀ y,
        PV.radius (y-x) ≤ ρ t k / 4 → A t k y = A t k x) →
      (∀ t ∈ Icc 0 S, SupBound (d t) 7 (G t) (Q b j ^ β)) →
      (∀ t ∈ Ioo 0 S, ∀ x, time S G t x + fderiv ℝ (G t) x
        ((u t - a • PV.Convolution.squareVelocity α (L t) (O t) (q t) +
          a • PV.Convolution.squareVelocity α (L t) (O t) (G t)) x) = r t x) →
      (∀ t ∈ Ioo 0 S, factor α a (d t) ≤ 4 * H b j) →
      (∀ t ∈ Ioo 0 S, ∃ s, HasDerivAt d s t ∧ |s / d t| ≤ c * H b j) →
      size (d 0) (g - G 0) ≤ Real.exp (-40 * Q b j ^ m) →
      (∀ t ∈ Icc 0 S, size (d t) (r t) ≤ Real.exp (-40 * Q b j ^ m)) →
      ∀ t ∈ Icc 0 S,
        size (d t) (q t - G t) ≤ Real.exp (-20 * Q b j ^ m) ∧
        (∀ w : Word, w.length ≤ 4 → ∀ x, |jet (d t) w (q t) x| < Q b j ^ (β+3) / 2) ∧
        (∀ B : Cut.Rotation, (∀ y, PV.radius (B y) = PV.radius y) →
          ∀ x : Point, ∀ W : Field, frame (d t) B (G t) =ᶠ[𝓝 x] W →
          ∀ w : Word, w.length ≤ 4 →
            |jet 1 w (frame (d t) B (q t) - W) x| ≤ Real.exp (-19 * Q b j ^ m)) := by
  obtain ⟨C,hC,hmargin⟩ := margin_of_plateaux (ι := ι) hα hu
  refine ⟨C,hC,?_⟩
  intro I F S z a b c β m j f g θ u G r d L O ρ μ h q A hreg hF hdata ha hc hb₀ hp
    hβ hm₀ hdur hG hd hδ h₁ hr hL hO hρ hμ hA hsum hplateau hb hres hν hg hinit hrsmall t ht
  let X : Velocity := fun s => Synthesis.velocity α (∑ k ∈ I, A s k)
  have hq := TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth hreg
  have split (s : ℝ) (hs : s ∈ Ioo 0 S) : active α a (X s) (q s) = u s :=
    active_split hu.le h hreg hF hdata (Ioo_subset_Icc_self hs)
  have hm (s : ℝ) (hs : s ∈ Ioo 0 S) :=
    hmargin (hδ s (Ioo_subset_Icc_self hs)) I (A s) (ρ s) (μ s) (q s - G s)
      (fun k hk =>
        (TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth
          (hF k hk)).slice (Ioo_subset_Icc_self hs))
      (hρ s hs) (hμ s hs)
      (fun k hk x => hA s hs k hk (TorusFlow.back (TorusFlow.of_solves h) s x))
      (hplateau s hs)
  refine recovery (X := X) (χ := fun s => PV.Convolution.mask (L s) (O s))
    hα hu ha hc hb₀ hp hβ hm₀ hdur hq hG hd hδ h₁ hr
    (fun s hs => Cut.valid_square (hL s hs) (hO s hs))
    (fun s hs => (hm s hs).1) ?_ hb ?_ ?_ hν hg ?_ hrsmall ht
  · intro s hs i w hw hn x hx
    exact ((hm s hs).2 i w hw hn x hx).trans (hsum s hs)
  · intro s hs x
    rw [split s hs]
    exact passive_equation h hreg (Ioo_subset_Icc_self hs) x
  · intro s hs x
    rw [square_replacement (split s hs)]
    exact hres s hs x
  · rw [TorusFlow.passive_initial]
    exact hinit

end GsqgSingular.GlobalEnergy
