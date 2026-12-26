/- Jianuo Xu, 2026. CC BY 4.0. Supremum measurability adapts
   Gsqg/FirstVerticalBudget.lean in x-jn/gsqg-blowup,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FirstProfilePlateau

@[expose] public section

/-!
# The vertical drift on the central plateau

Only velocities inside the plateau enter the continuity argument. The
supremum is taken over all horizontal lifts of the physical coordinates.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory FirstStretch Synthesis
open scoped Topology

variable {α δ T γ B D L : ℝ} {g : Path} {h : Field}

def band (δ : ℝ) := {z : Point | |z.2| ≤ 13/20 * δ}

def rate (δ : ℝ) (V : ℝ → Point → Point) (t : ℝ) :=
  ⨆ z : band δ, |(V t z).2|

/-- The actual supremum, with integrability and the pointwise majorization
needed to use it on a moving trajectory. -/
structure Budget (δ T γ : ℝ) (V : ℝ → Point → Point) : Prop where
  integrable : IntervalIntegrable (rate δ V) volume 0 T
  major : ∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ 13/20 * δ → |(V t z).2| ≤ rate δ V t
  bound : (∫ t in (0:ℝ)..T, rate δ V t) ≤ γ*δ/8

variable {V : ℝ → Point → Point}

theorem Budget.vertical (h : Budget δ T γ V) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ 13/20 * δ → |(V t z).2| ≤ g t) ∧
      (∫ t in (0:ℝ)..T, g t) ≤ γ*δ/8 :=
  ⟨rate δ V,h.integrable,h.major,h.bound⟩

theorem of_constant (hd : 0 < δ) (ht : 0 ≤ T)
    (hv : ∀ z : band δ, Continuous fun t : Icc 0 T => V t z)
    (hu : ∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ 13/20 * δ → |(V t z).2| ≤ B)
    (hb : T * B ≤ γ*δ/8) :
    Budget δ T γ V := by
  let z₀ : band δ := ⟨0,by change |(0:ℝ)| ≤ 13/20 * δ; rw [abs_zero]; positivity⟩
  have : Nonempty (band δ) := ⟨z₀⟩
  have H (t) (h : t ∈ Icc 0 T) : BddAbove (range fun z : band δ => |(V t z).2|) :=
    ⟨B,forall_mem_range.mpr (fun z => hu t h z z.property)⟩
  have hle (t) (h : t ∈ Icc 0 T) : rate δ V t ≤ B :=
    ciSup_le fun z => hu t h z z.property
  have hc : LowerSemicontinuous (fun t : Icc 0 T => rate δ V t) :=
    lowerSemicontinuous_ciSup (f := fun (z : band δ) (t : Icc 0 T) => |(V t z).2|)
      (fun t => H t t.property) (fun z => (hv z).snd.abs.lowerSemicontinuous)
  have hm : AEStronglyMeasurable (rate δ V) (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hc.measurable).aestronglyMeasurable
  have hi : IntervalIntegrable (fun _ => B) volume 0 T := intervalIntegrable_const
  have hr : IntervalIntegrable (rate δ V) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hi ⊢
    refine Integrable.mono' hi hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [Real.norm_of_nonneg (show 0 ≤ rate δ V t from (abs_nonneg _).trans (le_ciSup (H t h) z₀))]
    exact hle t h
  refine ⟨hr,fun t h z hz => le_ciSup (H t h) (⟨z,hz⟩ : band δ),
    (intervalIntegral.integral_mono_on ht hr hi hle).trans ?_⟩
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

def flow (α δ : ℝ) (g : Path) (t : ℝ) := velocity α (δ^α • g t)

theorem continuous_flow (ha : 1 < α) (hu : α < 2) (hd : 0 < δ) (hD : 0 ≤ D)
    (hs : ∀ t ∈ Icc 0 T, SmoothPeriodic (g t))
    (hp : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      ∀ x : Point, |x.2| ≤ 17/20 * δ → g t x = g u x)
    (hl : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ x, |g t x - g u x| ≤ D * |t-u|)
    (x : band δ) : Continuous fun t : Icc 0 T => flow α δ g t x := by
  apply LipschitzWith.continuous (K := ⟨driftCost α * D * δ,
    mul_nonneg (mul_nonneg (driftCost_pos ha hu).le hD) hd.le⟩)
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  rw [dist_eq_norm,Subtype.dist_eq, Real.dist_eq]
  exact (velocity_diff_bound ha hu hd (mul_nonneg hD (abs_nonneg _))
    (hs t t.property) (hs u u.property) (hl t t.property u u.property)
    (hp t t.property u u.property) x.property).trans_eq (by
      change _ = driftCost α * D * δ * _
      ring)

theorem time_freq_small (K : ℝ) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, time L * (K * FirstStretch.freq L) ≤ γ/8 := by
  have he : Tendsto (fun L : ℝ => K * (L⁻¹)^38) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (38:ℕ) ≠ 0),mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 38).const_mul K
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    he.eventually (ge_mem_nhds (by positivity : 0 < γ/8))] with L hL hl
  exact le_trans (le_of_eq (by unfold time FirstStretch.freq; field_simp)) hl

theorem of_profile (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∀ {g : Path} {h : Field}, Axis h → SmoothPeriodic h →
    (∀ t ∈ full L, SmoothPeriodic (g t)) →
    (∀ t ∈ full L, ∀ x : Point, |x.2| ≤ 17/20 * δ → g t x = h x) →
    (∀ t ∈ full L, ∀ x, |g t x - h x| ≤ D * FirstStretch.freq L) →
    (∀ t ∈ full L, ∀ u ∈ full L, ∀ x, |g t x - g u x| ≤ D * FirstStretch.freq L * |t-u|) →
    Budget δ (time L) γ (flow α δ g) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),time_freq_small (driftCost α * D) hγ]
    with L hL hb
  intro δ hd g h hx hh hs hp hw hl
  have hD' := mul_nonneg hD (freq_pos hL).le
  refine of_constant hd (by unfold time; positivity) (continuous_flow ha hu hd hD' hs
    (fun t ht u ht' x hq => (hp t ht x hq).trans (hp u ht' x hq).symm) hl)
    (fun t ht x hq => vertical_bound ha hu hd hD' (hs t ht) hh (hw t ht) (hp t ht) hq hx) ?_
  convert mul_le_mul_of_nonneg_right hb hd.le using 1 <;> ring

end GsqgSingular.FirstProfile
