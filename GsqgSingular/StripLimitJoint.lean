/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitC1
public import GsqgSingular.StripLimitTrace

@[expose] public section

/-!
# Simultaneous scalar and velocity traces of one maximal solution

The spatial Hölder exponent sets for the scalar derivatives and the
velocity are independent. All convergence statements refer to the same
selected initial datum.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

variable {α T c R : ℝ} {a : Amplitude} {q : Profile} {δ : ℕ → ℝ}
variable {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}
variable {J K : Set ℝ} {B F : ℕ → ℝ} {D G : ℝ → ℕ → ℝ}

/-- Both sets of majorants apply to the scalar and the two first partials. -/
def ScalarSeries (T : ℝ) (a : Amplitude) (q : Profile) (K : Set ℝ)
    (F : ℕ → ℝ) (G : ℝ → ℕ → ℝ) : Prop :=
  (Summable F ∧ ∀ n i, i ≤ n → ∀ t ∈ Ico 0 T, ∀ w : List Bool, w.length ≤ 1 → ∀ x,
    |a n i| * ‖differential w (q n i t) x‖ ≤ F i) ∧
  ∀ β ∈ K, Summable (G β) ∧ ∀ n i, i ≤ n → ∀ t ∈ Ico 0 T,
    ∀ w : List Bool, w.length ≤ 1 → ∀ x y,
      |a n i| * dist (differential w (q n i t) x) (differential w (q n i t) y)
        ≤ G β i * dist x y ^ β

theorem Expansion.derivative (he : Expansion T a q θ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 T) (w : List Bool) :
    differential w (θ n t) =
      fun x => ∑ i ∈ Finset.range (n+1), a n i * differential w (q n i t) x := by
  rw [funext (he.2 n t ht)]
  exact differential_sum _ _ (fun i => q n i t)
    (fun i hi => he.1 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht) w

theorem ScalarSeries.uniform (hq : ScalarSeries T a q K F G)
    (he : Expansion T a q θ) (n : ℕ) :
    ScalarBounds T (θ n) K (∑' i, |F i|) (fun β => ∑' i, |G β i|) := by
  intro w hw t ht
  rw [he.derivative n (Ico_subset_Icc_self ht)]
  constructor
  · intro x
    refine norm_sum_le_series _ hq.1.1 _ fun i hi => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact hq.1.2 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht w hw x
  · intro β hβ x y
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hn : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((hq.2 β hβ).1.abs.sum_le_tsum (Finset.range (n+1)) (fun _ _ => abs_nonneg _)) hn)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, ← dist_eq_norm]
    exact ((hq.2 β hβ).2 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht w hw x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hn)

theorem differential_tendsto {b : ℝ} {ψ : Path} (h : UniformMixed b θ ψ)
    {t : ℝ} (ht : t ∈ Icc 0 b) (hθ : ∀ n, SmoothPeriodic (θ n t))
    (hψ : SmoothPeriodic (ψ t)) (w : List Bool) (x : Point) :
    Tendsto (fun n => differential w (θ n t) x) atTop (𝓝 (differential w (ψ t) x)) := by
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h 0 w ε hε] with i hi
  rw [(differential_smooth w (hθ i)).2 y k, (differential_smooth w hψ).2 y k]
  simpa only [Real.dist_eq, derivative, iteratedDerivWithin_zero] using hi t ht y hy

theorem ScalarSeries.limit (hq : ScalarSeries T a q K F G)
    (he : Expansion T a q θ) (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    {φ : ℕ → ℕ} {ψ : Path}
    (hψ : ∀ t ∈ Ico 0 T, SmoothPeriodic (ψ t))
    (hlim : ∀ b : ℝ, 0 < b → b < T → UniformMixed b (θ ∘ φ) ψ) :
    ScalarBounds T ψ K (∑' i, |F i|) (fun β => ∑' i, |G β i|) := by
  intro w hw t ht
  obtain ⟨b, htb, hbt⟩ := exists_between ht.2
  have ht' : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  have hθ (n : ℕ) : SmoothPeriodic ((θ ∘ φ) n t) :=
    Lifetime.slice (hs (φ n)) (Ico_subset_Icc_self ht)
  have hl := differential_tendsto (hlim b (ht.1.trans_lt htb) hbt) ht' hθ (hψ t ht) w
  exact ⟨fun x => le_of_tendsto (hl x).norm (Eventually.of_forall fun n =>
    (hq.uniform he (φ n) w hw t ht).1 x), fun β hβ x y =>
      le_of_tendsto ((hl x).dist (hl y)) (Eventually.of_forall fun n =>
        (hq.uniform he (φ n) w hw t ht).2 β hβ x y)⟩

/-- The maximal velocity, extended continuously to T, with its actual
mean squared speed on the entire closed time interval. -/
def VelocityTrace (T : ℝ) (v : Velocity) (J : Set ℝ) (M : ℝ) (A : ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set Point)) ∧
  (∀ t ∈ Icc 0 T, Periodic (v t)) ∧ (∀ t ∈ Icc 0 T, speedSqMean (v t) ≤ 2 * M ^ 2) ∧
  Tendsto (fun t => speedSqMean (v t)) (𝓝[<] T) (𝓝 (speedSqMean (v T))) ∧
  (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ M) ∧
  (∀ β ∈ J, ∀ t ∈ Icc 0 T, ∀ x y, dist (v t x) (v t y) ≤ A β * dist x y ^ β) ∧
  TendstoUniformly v (v T) (𝓝[<] T) ∧
  ∀ β ∈ J, ∀ γ : ℝ, 0 ≤ γ → γ < β → SmoothTrace.SeminormLimit T γ v (v T)

/-- The selected datum and trajectory are common to all terminal conclusions.
No choice of a new subsequence is made after fixing the limiting datum. -/
theorem extract_joint_bounded (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hR : 0 < R)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ)
    (hi : BoundedJets g) (hp : PrefixJets T a q) (hd : LastDrop α T c R a q δ)
    (hj : ∃ β ∈ J, 0 < β) (hv : VelocitySeries α T a q J B D)
    (hk : ∃ β ∈ K, 0 < β) (hq : ScalarSeries T a q K F G) :
    ∃ (f : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) ∧
      BlowupAt α T (center f.val) ∧
      ∃ χ w, Maximal α (center f.val) χ w ∧ Diverges α χ T ∧
        ScalarTrace T χ K (fun β => ∑' i, |G β i|) ∧
        VelocityTrace T w J (∑' i, |B i|) (fun β => ∑' i, |D β i|) := by
  have hT := (hs 0).positive
  obtain ⟨f, φ, hφ, hz, hl, ψ, v, hm, _, hpre⟩ := SmoothLimit.extract hα hu.le
    hi hs (hp.bounded hs he) (hd.terminal_energy hα hu hc hR hs he)
  have hlim (t : ℝ) (ht : t ∈ Ico 0 T) (x : Point) :
      Tendsto (fun n => u (φ n) t x) atTop (𝓝 (v t x)) := by
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    have hb := ht.1.trans_lt htb
    exact SmoothLimit.velocity_limit hα hu.le hz (fun n => Lifetime.restrict (hs (φ n)) hb hbt.le)
      (hpre b hb hbt).1 ⟨ht.1,htb.le⟩ x
  have hM (t : ℝ) (ht : t ∈ Ico 0 T) (x : Point) : ‖v t x‖ ≤ ∑' i, |B i| :=
    le_of_tendsto (hlim t ht x).norm (Eventually.of_forall fun n =>
      hv.uniform hu.le hs he (φ n) t ht x)
  have hH (β : ℝ) (hβ : β ∈ J) (t : ℝ) (ht : t ∈ Ico 0 T) (x y : Point) :
      dist (v t x) (v t y) ≤ (∑' i, |D β i|) * dist x y ^ β :=
    le_of_tendsto ((hlim t ht x).dist (hlim t ht y)) (Eventually.of_forall fun n =>
      hv.holder hu.le hs he β hβ (φ n) t ht x y)
  obtain ⟨w, hw, heq, hwc, hwp, hwm, hwh, hwt, hws⟩ :=
    SmoothTrace.terminal_velocity hT hm hl hM (A := fun β => ∑' i, |D β i|) hj hH
  have hew (t : ℝ) (ht : t ∈ Icc 0 T) : speedSqMean (w t) ≤ 2 * (∑' i, |B i|) ^ 2 :=
    SmoothTrace.speed_le (hwc.comp_continuous (f := fun x => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, trivial⟩)) (hwm t ht)
  have hev (t : ℝ) (ht : t ∈ Ico 0 T) : speedSqMean (v t) ≤ 2 * (∑' i, |B i|) ^ 2 := by
    rw [← heq ht]
    exact hew t (Ico_subset_Icc_self ht)
  have hψ (t : ℝ) (ht : t ∈ Ico 0 T) : SmoothPeriodic (ψ t) := by
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    exact Lifetime.slice (hpre b (ht.1.trans_lt htb) hbt).1 ⟨ht.1, htb.le⟩
  have hq' := hq.limit he hs hψ (φ := φ) (fun b hb hbt => (hpre b hb hbt).2.1)
  have htr := hq'.terminal hT (fun b hb hbt => (hpre b hb hbt).1) hev hk
  let χ : Path := fun t x => ψ t x - mean f.val
  have hw' : Maximal α (center f.val) χ w := Shift.maximal_sub_const hw (mean f.val)
  have he' : lifetime α (center f.val) = ENNReal.ofReal T :=
    (Shift.lifetime_centered α f.val).trans hl
  have hdiv := Lifetime.maximal_divergence (Stability.unique_closed hα hu.le)
    (uniformDuration hα hu.le)
    (Lifetime.integral_control hα hu.le (energyEstimate hα hu.le 4)) hw' he'
  exact ⟨f, φ, hφ, hz, ⟨centered_datum f.regular, hT, he', χ, w, hw', hdiv⟩,
    χ, w, hw', hdiv, htr.sub_const (mean f.val), hwc, hwp, hew, SmoothTrace.speed_terminal hT hwc,
    hwm, hwh, hwt, hws⟩

/-- Summable bounds on the individual initial profiles supply
the boundedness of the actual initial data used above. -/
theorem extract_joint (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hR : 0 < R)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ)
    (hi : InitialJets a q) (hp : PrefixJets T a q) (hd : LastDrop α T c R a q δ)
    (hj : ∃ β ∈ J, 0 < β) (hv : VelocitySeries α T a q J B D)
    (hk : ∃ β ∈ K, 0 < β) (hq : ScalarSeries T a q K F G) :
    ∃ (f : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) ∧
      BlowupAt α T (center f.val) ∧
      ∃ χ w, Maximal α (center f.val) χ w ∧ Diverges α χ T ∧
        ScalarTrace T χ K (fun β => ∑' i, |G β i|) ∧
        VelocityTrace T w J (∑' i, |B i|) (fun β => ∑' i, |D β i|) :=
  extract_joint_bounded hα hu hc hR hs he (hi.bounded hs he) hp hd hj hv hk hq

end GsqgSingular.StripLimit
