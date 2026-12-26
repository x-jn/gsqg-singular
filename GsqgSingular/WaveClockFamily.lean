/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WaveClock
public import GsqgSingular.ClockContinuity

@[expose] public section

/-!
# Stretching clocks of a continuous family at a prescribed cutoff

The scales are fixed across the family. A single joining-time function
works for all convergent nets of parameters. No logarithmic size bound on
the stretch is needed for the coefficient continuity.
-/

noncomputable section
namespace GsqgSingular.ClockContinuity

open Real Set Filter GsqgSingular.TimeChange GsqgSingular.MovingFrame
open GsqgSingular.StripTimes
open scoped Topology

theorem step_one_at {α c τ lo hi c₀ A : ℝ} (ha : 0 < α) (ha' : α < 2)
    (hc : 0 < c) (C : ℝ) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hτ : 0 < τ) (hc₀ : 0 < c₀) (hA : exponent α ≤ A) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ),
    1 ≤ P → q l * P ≤ q l ^ 3 → T ≤ nextScale l ^ 40 → τ * l ^ 40 / P ≤ T →
    ∀ {X : Type*} [TopologicalSpace X] (M : X → ℝ → Mat) (F : ∀ y, Frame T (M y))
      (b₀ : X → ℝ → ℝ),
      (Continuous fun z : X × Icc 0 T => M z.1 z.2) →
      (Continuous fun z : X × Icc (T-τ*l^40/P) T => b₀ z.1 z.2) →
      (∀ y, ∀ u ∈ Icc 0 T, ∀ r ∈ Icc u T, (F y).g u ≤ l * (F y).g r) →
      (∀ y, H2 (T-τ*l^40/P) T c C P l (longitudinal (F y)) (b₀ y) (transverse (F y))) →
      ∃ t : X → ℝ,
        (∀ y, t y ∈ Ioo (T-τ*l^40/P) T ∧ lam f F y (t y) = q l ^ A ∧
          (∀ r ∈ Icc (T-τ*l^40/P) T, lam f F y r = q l ^ A → r = t y) ∧
          T-t y ≤ √(q l)/P ∧
          (∫ r in (0:ℝ)..t y, vel α (q l * P) F y r) ≤ q l ^ (-1000:ℝ) ∧
          Late (t y) T α (max 1 C) l (q l) (FirstScale.duration c₀ f (nextScale l)) f
            (F y).g (b₀ y) (transverse (F y)) (vel α (q l * P) F y) A) ∧
        Coefficients α (q l * P) f (q l) F b₀ t ∧
        (∀ {ι : Type*} {p : Filter ι} {w : ι → X} {x : X}, Tendsto w p (𝓝 x) →
          Limits α (q l * P) f (q l) F b₀ t w x p) := by
  filter_upwards [scalar_clock_at ha ha' hc C hlo hlh hτ hc₀ hA,
    eventually_gt_atTop 0] with l h hl
  intro f hf T P hP hheight hT hwindow X _ M F b₀ hM hb hg hh
  have hp := zero_lt_one.trans_le hP
  have ht₀ : 0 ≤ T := le_trans (by positivity) hwindow
  have hw := sub_nonneg.mpr hwindow
  choose t ht he hu using fun y =>
    h f hf T P (F y).g (longitudinal (F y)) (b₀ y) (transverse (F y))
      hP hheight hT hwindow (F y).positive (F y).dg (hg y) (hh y)
  have hcoef : Coefficients α (q l * P) f (q l) F b₀ t :=
    coefficients hw ht₀ hM hb (fun y => Ioo_subset_Icc_self (ht y)) he
      (fun y => (hu y).1) (fun y => (hu y).2.2.2.1.rescale)
  refine ⟨t,fun y => ⟨ht y,he y,(hu y).1,(hu y).2.1,(hu y).2.2.1,(hu y).2.2.2.1⟩,hcoef,?_⟩
  intro ι p w x hx
  exact hcoef.limits (hlo.trans_le hf.1)
    (fun y => Icc_subset_Icc hw le_rfl (Ioo_subset_Icc_self (ht y))) hx

end GsqgSingular.ClockContinuity
