/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileUniformPersistence
public import GsqgSingular.FirstProfileAssignment
public import GsqgSingular.FirstProfileInput
public import GsqgSingular.SmoothTraceCompact

@[expose] public section

/-!
# All-time continuity in the spatial smooth topology

The exterior is permitted to be a cell restriction of a trial. Its
mass on the cell is the only quantity required uniformly. At each
fixed set of scales the complete graph path depends continuously on
the parameters in every spatial order, provided the graphs converge
uniformly in the indicated topology.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory GraphLevel SmoothStability Scales
open scoped Real ContDiff Topology

variable {α b δ f γ M A : ℝ} {d : FrameChain.WaveBounds} {K E : ℕ → ℝ}
  {X : Type*} [TopologicalSpace X]

set_option maxHeartbeats 900000

theorem State.decay {a g : Path}
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (H : State α b δ f γ M d K a g)
    (hc : OnCell (T b) δ a)
    (hE : ∀ t ∈ Icc 0 (T b), ∀ i : ℕ, ∀ z,
      ‖iteratedFDeriv ℝ i (PeriodicYoung.stream α δ (a t)) z‖ ≤ E i)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T b)) (k : Mode) :
    let c := δ^α
    Decay.weight k ^ m * ‖fourier (g t) k‖ ≤
      rapidCost (T b) (‖c‖ * (M/δ^5)) (fun i => ‖c‖ * (K i / δ^i)) E m / c := by
  intro c
  have hp : 0 < c := Real.rpow_pos_of_pos hδ _
  have hj : COne (T b) (c • g) := H.joint.const_smul c
  have hr (r) (h : r ∈ Icc 0 (T b)) : SmoothPeriodic ((c • g) r) :=
    GlobalEnergy.smul_reg (H.regular r h) c
  have hs (r) (h : r ∈ Icc 0 (T b)) (i : ℕ) (z : Point) :
      ‖iteratedFDeriv ℝ i ((c • g) r) z‖ = ‖c‖ * ‖iteratedFDeriv ℝ i (g r) z‖ := by
    change ‖iteratedFDeriv ℝ i (fun x => c • g r x) z‖ = _
    rw [iteratedFDeriv_const_smul_apply'
      (((H.regular r h).1.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞)).contDiffAt), norm_smul]
  have ht₀ : (0:ℝ) ∈ Icc 0 (T b) := ⟨le_rfl,(T_pos b).le⟩
  have h₅ (r) (h : r ∈ Icc 0 (T b)) (i : ℕ) (hi : i ≤ 5) (z : Point) :
      ‖iteratedFDeriv ℝ i ((c • g) r) z‖ ≤ ‖c‖ * (M/δ^5) := by
    rw [hs r h]
    exact mul_le_mul_of_nonneg_left (remove_scale hδ hd hi (H.fifth r h i hi z)) (norm_nonneg _)
  have h₀ (i : ℕ) (z : Point) :
      ‖iteratedFDeriv ℝ i ((c • g) 0) z‖ ≤ ‖c‖ * (K i / δ^i) := by
    rw [hs 0 ht₀]
    exact mul_le_mul_of_nonneg_left (remove_scale hδ hd le_rfl (H.start i z)) (norm_nonneg _)
  have hh := uniform_persistence (Φ := fun r => PeriodicYoung.stream α δ (a r))
    (A := fun i => ‖c‖ * (K i / δ^i)) ha hu.le (T_pos b) hj hr h₅ h₀
    (fun r h => ⟨PeriodicYoung.stream_smooth ha hu hδ hd (hc.integrable r h),
      PeriodicYoung.stream_periodic ha hu δ _⟩)
    hE (fun _ h => H.scaled_advection hu h) m t ht k
  change Decay.weight k ^ m * ‖fourier (fun x => c * g t x) k‖ ≤ _ at hh
  rw [Constant.fourier_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at hh
  rw [le_div_iff₀ hp,mul_assoc,mul_comm _ c,Real.norm_of_nonneg hp.le]
  exact hh

theorem smooth_family {a g : X → Path}
    (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (H : ∀ i, State α b δ f γ M d K (a i) (g i))
    (hc : ∀ i, OnCell (T b) δ (a i))
    (hA : ∀ i, ∀ t ∈ Icc 0 (T b), (∫ q in cell, ‖a i t q‖) ≤ A)
    (hg : ∀ x : X × Icc (0:ℝ) (T b), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y : X × Icc (0:ℝ) (T b) in 𝓝 x, ∀ z, |g y.1 y.2 z - g x.1 x.2 z| ≤ ε) :
    Continuous (fun x : X × Icc (0:ℝ) (T b) =>
      (⟨g x.1 x.2,(H x.1).regular x.2 x.2.property⟩ : Smooth)) := by
  choose C hC h using PeriodicYoung.stream_bound ha hu hδ hd
  let E := fun i => C i * A
  have he (i : X) (t) (ht : t ∈ Icc 0 (T b)) (j : ℕ) (z : Point) :
      ‖iteratedFDeriv ℝ j (PeriodicYoung.stream α δ (a i t)) z‖ ≤ E j :=
    (h j ((hc i).integrable t ht) z).trans
      (mul_le_mul_of_nonneg_left (hA i t ht) (hC j).le)
  apply continuous_of_rapid
  · intro k
    apply continuous_iff_continuousAt.mpr
    intro x
    have h₀ (y : X × Icc (0:ℝ) (T b)) : Continuous (g y.1 y.2) :=
      ((H y.1).regular y.2 y.2.property).1.continuous
    refine SmoothTrace.fourier_uniform (F := fun y : X × Icc (0:ℝ) (T b) => g y.1 y.2)
      ?_ (h₀ x) (Eventually.of_forall h₀) k
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hg x _ (half_pos hε)] with y hy
    intro z
    rw [dist_comm,Real.dist_eq]
    exact (hy z).trans_lt (half_lt_self hε)
  · intro m
    refine ⟨rapidCost (T b) (‖δ^α‖ * (M/δ^5))
      (fun j => ‖δ^α‖ * (K j / δ^j)) E m / δ^α,fun x k => ?_⟩
    exact (H x.1).decay ha hu hδ hd (hc x.1) (he x.1) m x.2 x.2.property k

variable {c C B P e : ℝ} {n : ℕ} {Ω : ℕ → Schauder.Window}
  {φ : ℝ → ℝ} {Y : TrialUpdate.Trials Ω α b δ c C → Event → ℝ}

theorem trial_smooth (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hP : 0 < P) (h : Band.Bump e φ)
    (A : ∀ i, Admissible e (Icc (-(T b)) 0) (signedDensity φ) (Y i))
    (hc : UniformGraph e (T b) Y)
    (H : ∀ i, State α b δ f γ M d K (TrialYoung.initialData ha hu.le B n (1/16) i)
      (scalar hP (T b) f δ (signedDensity φ) (Y i))) :
    Continuous (fun x : TrialUpdate.Trials Ω α b δ c C × Icc (0:ℝ) (T b) =>
      (⟨scalar hP (T b) f δ (signedDensity φ) (Y x.1) x.2,
        (H x.1).regular x.2 x.2.property⟩ : Smooth)) := by
  obtain ⟨D,hD,hb,_⟩ := density_bounds h
  refine smooth_family (a := TrialYoung.initialData ha hu.le B n (1/16))
    (g := fun i => scalar hP (T b) f δ (signedDensity φ) (Y i))
    (A := π * δ/2 * ∑ k ∈ Finset.range (n-0), Real.exp (-(α*c/2)*L b (0+k)))
    ha hu hδ hd H (OnCell.trial ha hu.le B n hδ) ?_ (profile_uniform hP A hD hb hc f δ)
  intro i t ht
  exact (trial_mass ha hu.le B n hδ i ht).trans
    (mul_le_mul_of_nonneg_left (TrialYoung.mass_le n 0 i) (by positivity))

end GsqgSingular.FirstProfile
