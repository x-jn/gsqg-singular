/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileContinuity

@[expose] public section

/-!
# Evaluation of an early profile on varying physical intervals

The assignment is given in the local uniform topology after rescaling.
It can be evaluated along any continuous choice of physical time on the
moving closed interval, including at both endpoints. The proof also
covers a zero interval length.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace GsqgSingular.EarlyProfile

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {S : X → ℝ} {W : X → Path} {p : Y → X} {t : Y → ℝ} {x : Y → Point}

theorem unit_index {a s : ℝ} (hs : s ∈ Icc 0 a) :
    s/a ∈ Icc (0:ℝ) 1 ∧ a*(s/a) = s := by
  rcases (hs.1.trans hs.2).eq_or_lt with ha | ha
  · have h : s = 0 := le_antisymm (hs.2.trans ha.ge) hs.1
    simp [h]
  exact ⟨⟨div_nonneg hs.1 ha.le,(div_le_one ha).mpr hs.2⟩,mul_div_cancel₀ _ ha.ne'⟩

theorem LocallyUniform.physical (h : LocallyUniform S W) (hS : Continuous S)
    (hw : ∀ a, Continuous (fun z : Icc 0 (S a) × Point => W a z.1 z.2))
    (hp : Continuous p) (ht : Continuous t) (hx : Continuous x)
    (hi : ∀ y, t y ∈ Icc 0 (S (p y))) :
    Continuous (fun y => W (p y) (t y) (x y)) := by
  refine continuous_iff_continuousAt.mpr fun y => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  let a := p y
  have hs := (hi y).1.trans (hi y).2
  let s (z : Y) : Icc 0 (S a) :=
    ⟨S a * (t z / S (p z)),unit_time hs (unit_index (hi z)).1⟩
  have hst : ContinuousAt s y := by
    apply tendsto_subtype_rng.mpr
    change ContinuousAt (fun z => S a * (t z / S (p z))) y
    by_cases hz : S a = 0
    · simp only [hz,zero_mul]
      exact continuousAt_const
    exact continuousAt_const.mul (ht.continuousAt.div (hS.comp hp).continuousAt hz)
  have hv : ContinuousAt (fun z => W a (s z) (x z)) y :=
    (hw a).continuousAt.comp (hst.prodMk hx.continuousAt)
  have hc := h a _ (isCompact_closedBall (x y) 1) (ε/2) (half_pos hε)
  filter_upwards [(hp.tendsto y).eventually hc,
    (hx.tendsto y).eventually (Metric.closedBall_mem_nhds _ zero_lt_one),
    Metric.continuousAt_iff'.mp hv _ (half_pos hε)] with z hz hz' hv'
  have h₁ := hz _ (unit_index (hi z)).1 _ hz'
  rw [(unit_index (hi z)).2] at h₁
  have h₂ : (s y : ℝ) = t y := (unit_index (hi y)).2
  rw [h₂] at hv'
  refine (dist_triangle _ (W a (s z) (x z)) _).trans_lt ?_
  rw [← add_halves ε]
  exact add_lt_add (by rw [Real.dist_eq]; exact h₁) hv'

theorem LocallyUniform.normalized (h : LocallyUniform S W) (hS : Continuous S)
    (hw : ∀ a, Admissible (S a) (W a)) (ht : ∀ a, 0 ≤ S a) :
    Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      W z.1.1 (S z.1.1 * z.1.2) z.2) :=
  h.physical hS (fun a => (hw a).continuous) continuous_fst.fst
    ((hS.comp continuous_fst.fst).mul continuous_fst.snd.subtypeVal) continuous_snd
    (fun z => unit_time (ht _) z.1.2.property)

theorem LocallyUniform.extend (h : LocallyUniform S W) (hS : Continuous S)
    (hw : ∀ a, Admissible (S a) (W a)) (ht : ∀ a, 0 ≤ S a) :
    Continuous (fun z : (X × ℝ) × Point =>
      W z.1.1 (min (max 0 z.1.2) (S z.1.1)) z.2) :=
  h.physical hS (fun a => (hw a).continuous) continuous_fst.fst
    ((continuous_const.max continuous_fst.snd).min (hS.comp continuous_fst.fst)) continuous_snd
    (fun _ => ⟨le_min (le_max_left _ _) (ht _),min_le_right _ _⟩)

end GsqgSingular.EarlyProfile
