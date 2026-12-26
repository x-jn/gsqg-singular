/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothLimit
public import GsqgSingular.Endpoint
public import GsqgSingular.EqualInvariants

@[expose] public section

/-!
# Centering the limiting datum and retaining velocity estimates

All statements use the true velocity. The common time of the approximants
is the exact lifespan of the centered limiting datum. Their uniform velocity
bounds, when available, pass to the maximal solution with unchanged constants.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real
namespace GsqgSingular.SmoothLimit
open SmoothStability

variable {α S T M K β : ℝ} {f : Smooth} {g : ℕ → Smooth}
variable {θ : ℕ → Path} {u : ℕ → Velocity} {ψ : Path} {v : Velocity}

theorem continuous_energy (m : ℕ) :
    Continuous (fun f : Smooth => hsEnergy m (fourier f.val)) := by
  let z : Smooth := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩
  have hz : fourier z.val = 0 := by funext k; simp [fourier, z]
  simpa only [sqDist, hz, sub_zero] using continuous_sqDist m z

private def components (w : Smooth × Smooth) : Point → Point :=
  fun x => (w.1.val x, w.2.val x)

private theorem speed_sum (w : Smooth × Smooth) :
    speedSqMean (components w) = hsEnergy 0 (fourier w.1.val) + hsEnergy 0 (fourier w.2.val) := by
  have h₁ := w.1.regular.1.continuous
  have h₂ := w.2.regular.1.continuous
  have hi₁ : IntegrableOn (fun x => w.1.val x ^ 2) cell :=
    (h₁.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hi₂ : IntegrableOn (fun x => w.2.val x ^ 2) cell :=
    (h₂.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  rw [speedSqMean, mean]
  simp only [components, hsEnergy, hsWeight, pow_zero, one_mul]
  rw [integral_add hi₁ hi₂, mul_add, (Parseval.parseval h₁).tsum_eq,
    (Parseval.parseval h₂).tsum_eq]

private theorem continuous_speed : Continuous (fun w : Smooth × Smooth => speedSqMean (components w)) :=
  (((continuous_energy 0).comp continuous_fst).add
    ((continuous_energy 0).comp continuous_snd)).congr fun w => (speed_sum w).symm

/-- Kinetic energy converges at each common classical time, with no
assumption of conservation. -/
theorem speed_limit (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f)) (hj : ∀ n, Solves α (g n).val S (θ n) (u n))
    (h : Solves α f.val S ψ v) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Tendsto (fun n => speedSqMean (u n t)) atTop (𝓝 (speedSqMean (v t))) := by
  let z : ℕ → domain α S := fun n => ⟨g n, θ n, u n, hj n⟩
  let a : domain α S := ⟨f, ψ, v, h⟩
  let s : Icc (0:ℝ) S := ⟨t, ht⟩
  have hz : Tendsto z atTop (𝓝 a) := tendsto_subtype_rng.mpr hc
  have hlim : Tendsto (fun n => velocityFlow hα hu S (z n) s) atTop
      (𝓝 (velocityFlow hα hu S a s)) :=
    (show Continuous (fun f => velocityFlow hα hu S f s) from
      (continuous_eval_const s).comp (velocityFlow hα hu S).continuous).continuousAt.tendsto.comp hz
  have hval : components (velocityFlow hα hu S a s) = v t :=
    funext (velocityFlow_eq hα hu a h s)
  rw [← hval]
  exact (continuous_speed.continuousAt.tendsto.comp hlim).congr fun i =>
    congrArg speedSqMean (funext (velocityFlow_eq hα hu (z i) (hj i) s))

theorem UniformMixed.at_point (h : UniformMixed S θ ψ) {t : ℝ} (ht : t ∈ Icc 0 S)
    {x : Point} (hx : x ∈ cell) : Tendsto (fun n => θ n t x) atTop (𝓝 (ψ t x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h 0 [] ε hε] with i hi
  simpa only [Real.dist_eq, derivative, differential, iteratedDerivWithin_zero] using hi t ht x hx

/-- The convergence holds on the entire periodic lift, including the seams. -/
theorem velocity_limit (hα : 1 < α) (hu : α ≤ 2)
    (hc : Tendsto g atTop (𝓝 f)) (hj : ∀ n, Solves α (g n).val S (θ n) (u n))
    (h : Solves α f.val S ψ v) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    Tendsto (fun n => u n t x) atTop (𝓝 (v t x)) := by
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  simp only [(hj _).velocityPeriodic t ht y k, h.velocityPeriodic t ht y k]
  have hp := (closed_convergence hα hu hc hj h).2
  exact (hp.1.at_point ht hy).prodMk_nhds (hp.2.at_point ht hy)

/-- Exact terminal extraction after subtracting the mean. The convergence
of velocities and their squared L² means identifies the same maximal
velocity as for the uncentered problem. -/
theorem extract_centered (hα : 1 < α) (hu : α ≤ 2)
    (hi : BoundedJets g) (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop) :
    ∃ (f : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) ∧
      BlowupAt α T (center f.val) ∧
      ∃ χ v, Maximal α (center f.val) χ v ∧ Diverges α χ T ∧
        ∀ t ∈ Ico 0 T,
          Tendsto (fun n => speedSqMean (u (φ n) t)) atTop (𝓝 (speedSqMean (v t))) ∧
          ∀ x, Tendsto (fun n => u (φ n) t x) atTop (𝓝 (v t x)) := by
  obtain ⟨f, φ, hφ, hc, hl, ψ, v, hm, _, hs⟩ := extract hα hu hi hj hb htop
  let χ : Path := fun t x => ψ t x - mean f.val
  have hm' : Maximal α (center f.val) χ v := Shift.maximal_sub_const hm (mean f.val)
  have he : lifetime α (center f.val) = ENNReal.ofReal T :=
    (Shift.lifetime_centered α f.val).trans hl
  have hd := Lifetime.maximal_divergence (Stability.unique_closed hα hu)
    (uniformDuration hα hu) (Lifetime.integral_control hα hu (energyEstimate hα hu 4)) hm' he
  refine ⟨f, φ, hφ, hc, ⟨centered_datum f.regular, (hj 0).positive, he, χ, v, hm', hd⟩,
    χ, v, hm', hd, fun t ht => ?_⟩
  obtain ⟨b, htb, hbt⟩ := exists_between ht.2
  have hb₀ := ht.1.trans_lt htb
  have hmem : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  have hk := fun n => Lifetime.restrict (hj (φ n)) hb₀ hbt.le
  exact ⟨speed_limit hα hu hc hk (hs b hb₀ hbt).1 hmem,
    velocity_limit hα hu hc hk (hs b hb₀ hbt).1 hmem⟩

/-- A conditional strengthening with a uniform kinetic-energy bound. -/
theorem extract_energy (hα : 1 < α) (hu : α ≤ 2)
    (hi : BoundedJets g) (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop)
    (hme : ∀ n, ∀ t ∈ Ico 0 T, speedSqMean (u n t) ≤ M) :
    ∃ f : Smooth, BlowupAt α T (center f.val) ∧
      ∃ χ v, Maximal α (center f.val) χ v ∧ Diverges α χ T ∧
        ∀ t ∈ Ico 0 T, speedSqMean (v t) ≤ M := by
  obtain ⟨f, φ, _, _, hblow, χ, v, hm, hd, hc⟩ := extract_centered hα hu hi hj hb htop
  exact ⟨f, hblow, χ, v, hm, hd, fun t ht =>
    le_of_tendsto (hc t ht).1 (Eventually.of_forall fun n => hme (φ n) t ht)⟩

/-- Global C⁰ bounds on the velocity pass with the original constant. -/
theorem extract_sup (hα : 1 < α) (hu : α ≤ 2)
    (hi : BoundedJets g) (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop)
    (hmv : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ M) :
    ∃ f : Smooth, BlowupAt α T (center f.val) ∧
      ∃ χ v, Maximal α (center f.val) χ v ∧ Diverges α χ T ∧
        ∀ t ∈ Ico 0 T, ∀ x, ‖v t x‖ ≤ M := by
  obtain ⟨f, φ, _, _, hblow, χ, v, hm, hd, hc⟩ := extract_centered hα hu hi hj hb htop
  exact ⟨f, hblow, χ, v, hm, hd, fun t ht x =>
    le_of_tendsto ((hc t ht).2 x).norm (Eventually.of_forall fun n => hmv (φ n) t ht x)⟩

/-- Simultaneous transfer for all exponents in a set. The storage of
one subsequence is independent of the Hölder exponent. -/
theorem extract_holder (hα : 1 < α) (hu : α ≤ 2)
    (hi : BoundedJets g) (hj : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hb : PrefixBound T θ)
    (htop : Tendsto (fun n => hsEnergy 4 (fourier (θ n T))) atTop atTop)
    (hmv : ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ M)
    {J : Set ℝ} {C : ℝ → ℝ}
    (hH : ∀ β ∈ J, ∀ n, ∀ t ∈ Ico 0 T, ∀ x y,
      dist (u n t x) (u n t y) ≤ C β * dist x y ^ β) :
    ∃ f : Smooth, BlowupAt α T (center f.val) ∧
      ∃ χ v, Maximal α (center f.val) χ v ∧ Diverges α χ T ∧
        (∀ t ∈ Ico 0 T, ∀ x, ‖v t x‖ ≤ M) ∧
        ∀ β ∈ J, ∀ t ∈ Ico 0 T, ∀ x y, dist (v t x) (v t y) ≤ C β * dist x y ^ β := by
  obtain ⟨f, φ, _, _, hblow, χ, v, hm, hd, hc⟩ := extract_centered hα hu hi hj hb htop
  exact ⟨f, hblow, χ, v, hm, hd,
    fun t ht x => le_of_tendsto ((hc t ht).2 x).norm
      (Eventually.of_forall fun n => hmv (φ n) t ht x),
    fun β hβ t ht x y => le_of_tendsto (((hc t ht).2 x).dist ((hc t ht).2 y))
      (Eventually.of_forall fun n => hH β hβ (φ n) t ht x y)⟩

end GsqgSingular.SmoothLimit
