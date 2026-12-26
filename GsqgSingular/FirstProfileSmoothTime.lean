/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileState
public import GsqgSingular.SmoothTopology
public import GsqgSingular.Constant

@[expose] public section

/-!
# Time continuity of the actual strip in the smooth topology

We recover convergence in every spatial Sobolev norm directly from
the capped estimates. Even on the closed time interval no derivative
of the external stream in time is used.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory SmoothStability Galerkin
open scoped ContDiff Topology

variable {S α B b δ f γ M : ℝ} {θ Φ : Path}

set_option maxHeartbeats 900000

theorem continuous_of_rapid {X : Type*} [TopologicalSpace X] (F : X → Smooth)
    (hc : ∀ k, Continuous (fun i => fourier (F i).val k))
    (hb : ∀ m : ℕ, ∃ K : ℝ, ∀ i, ∀ k, Decay.weight k ^ m * ‖fourier (F i).val k‖ ≤ K) :
    Continuous F := by
  apply observe_embedding.continuous_iff.mpr
  refine continuous_pi fun m => continuous_iff_continuousAt.mpr fun t => ?_
  let v := fun i => fourier (F i).val - fourier (F t).val
  have h (j : ℕ) : ∃ K : ℝ, ∀ i, ∀ k, Decay.weight k ^ j * ‖v i k‖ ≤ K := by
    obtain ⟨K,hK⟩ := hb j
    refine ⟨K+K,fun i k => ?_⟩
    have hp := Decay.weight_pos k
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity :
        0 ≤ Decay.weight k ^ j)).trans ?_
    rw [mul_add]
    exact add_le_add (hK i k) (hK t k)
  obtain ⟨C,hC⟩ := h (2*m+4)
  obtain ⟨D,hD⟩ := h 0
  simp only [pow_zero,one_mul] at hD
  let r := fun i => sqDist m (F t).val (F i).val
  have hr : Continuous r := by
    refine continuous_tsum (f := fun k i => hsWeight m k * ‖v i k‖^2)
      (fun k => continuous_const.mul (((hc k).sub continuous_const).norm.pow 2))
      ((Decay.summable_plane.mul_left C).mul_right D) ?_
    intro k i
    have h₁ : hsWeight m k * ‖v i k‖ ≤ C * (1 / Decay.weight k ^ 4) := by
      refine (mul_le_mul_of_nonneg_right (Rate.weight_le m k) (norm_nonneg _)).trans ?_
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
      exact le_trans (le_of_eq (by rw [mul_right_comm,← pow_add])) (hC i k)
    have hw : 0 ≤ hsWeight m k := by unfold hsWeight; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _)),sq,← mul_assoc]
    exact mul_le_mul h₁ (hD i k) (norm_nonneg _) ((mul_nonneg hw (norm_nonneg _)).trans h₁)
  have hr₀ : r t = 0 := by
    unfold r
    rw [← dist_sq_eq,dist_self]
    norm_num
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [hr.continuousAt.eventually
    (gt_mem_nhds (hr₀.trans_lt (sq_pos_of_pos hε)))] with i hi
  exact (sq_lt_sq₀ _root_.dist_nonneg hε.le).mp ((dist_sq_eq m (F t) (F i)).trans_lt hi)

open Synthesis

def UniformRapid (S : ℝ) (θ : Path) :=
  ∀ m : ℕ, ∃ K : ℝ, ∀ t ∈ Icc 0 S, ∀ k, Decay.weight k ^ m * ‖fourier (θ t) k‖ ≤ K

theorem uniform_moment (hΦ : ∀ t ∈ Icc 0 S, SmoothPeriodic (Φ t))
    (hE : ∀ i : ℕ, ∃ A : ℝ, ∀ t ∈ Icc 0 S, ∀ z, ‖iteratedFDeriv ℝ i (Φ t) z‖ ≤ A)
    (j : ℕ) : ∃ A, ∀ t ∈ Icc 0 S, Cap.moment (fourier (Φ t)) j ≤ A := by
  choose A hA using hE
  let M := ∑ i ∈ Finset.range (j+4), |A i|
  refine ⟨∑' k, major j M k, fun t ht => ?_⟩
  refine Summable.tsum_le_tsum ?_ (moments (hΦ t ht) j) (summable_major j M)
  have h := hΦ t ht
  apply moment_major (n := j) (h.1.of_le (by simp)) h.2
  intro i hi z
  exact ((hA i t ht z).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |A i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))

theorem rapid_transport (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hc : COne S θ) (hg : ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t))
    (hb : ∀ t ∈ Icc 0 S, ∀ i ≤ 5, ∀ z, ‖iteratedFDeriv ℝ i (θ t) z‖ ≤ B)
    (hΦ : ∀ t ∈ Icc 0 S, SmoothPeriodic (Φ t))
    (hE : ∀ i : ℕ, ∃ A : ℝ, ∀ t ∈ Icc 0 S, ∀ z, ‖iteratedFDeriv ℝ i (Φ t) z‖ ≤ A)
    (hd : ∀ t ∈ Icc 0 S, Transport α S θ Φ t) :
    UniformRapid S θ := by
  let a := fun t => fourier (θ t)
  let b := fun t => fourier (Φ t)
  have hm (t) (ht : t ∈ Icc 0 S) : Cap.Moment (a t) 2 := moments (hg t ht) 2
  have hh (t) (ht : t ∈ Icc 0 S) :=
    coeff_eq hu hS ht hc ((hg t ht).1.of_le (by simp)) (hg t ht).2 (hm t ht)
      ((potential_regular hu (hg t ht)).1.of_le (by simp)) (hΦ t ht) (hd t ht)
  have h₅ (t) (ht : t ∈ Icc 0 S) : ContDiff ℝ (5:ℕ) (θ t) := (hg t ht).1.of_le (by simp)
  have h₆ : ∃ A, ∀ t ∈ Icc 0 S, Cap.moment (a t) 2 ≤ A := by
    refine ⟨∑' k, major 2 B k,fun t ht => ?_⟩
    exact Summable.tsum_le_tsum (moment_major (n := 2) (h₅ t ht) (hg t ht).2 (hb t ht))
      (hm t ht) (summable_major 2 B)
  obtain ⟨C,hC⟩ := hc.coeff_bound hS
  have h₁ := Cap.rapid (a := a) (b := b) (C := C) ha hu (moments (hg 0 ⟨le_rfl,hS.le⟩))
    hm (fun t ht => moments (hΦ t ht)) (fun _ _ => fourier_symmetric _)
    (fun t ht k => (hc.coeff_deriv hS k ht).congr_deriv (hh t ht k))
    (summable_major 2 B)
    (fun t ht => norm_major (n := 2) (h₅ t ht) (hg t ht).2 (hb t ht))
    (fun t ht k => (congrArg (fun z : ℂ => ‖z‖) (hh t ht k)).symm.trans_le (hC t ht k))
    h₆ (uniform_moment hΦ hE)
  intro m
  obtain ⟨K,_,hK⟩ := h₁ m
  exact ⟨K,hK⟩

theorem UniformRapid.unscale {c : ℝ} (hp : 0 < c) (h : UniformRapid S (c • θ)) :
    UniformRapid S θ := by
  intro m
  obtain ⟨K,hK⟩ := h m
  refine ⟨K/c,fun t ht k => ?_⟩
  have hh := hK t ht k
  change Decay.weight k ^ m * ‖fourier (fun x => c * θ t x) k‖ ≤ K at hh
  rw [Constant.fourier_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at hh
  rw [le_div_iff₀ hp,mul_assoc,mul_comm _ c]
  exact hh

theorem UniformRapid.continuous (hS : 0 < S) (hc : COne S θ)
    (hg : ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t)) (h : UniformRapid S θ) :
    Continuous (fun t : Icc (0:ℝ) S => (⟨θ t,hg t t.property⟩ : Smooth)) := by
  apply continuous_of_rapid
  · intro k
    have hd : ContinuousOn (fun r => fourier (θ r) k) (Icc 0 S) :=
      fun t ht => (hc.coeff_deriv hS k ht).continuousWithinAt
    exact hd.domRestrict
  · intro m
    obtain ⟨K,hK⟩ := h m
    exact ⟨K,fun i => hK _ i.property⟩

variable {d : FrameChain.WaveBounds} {K : ℕ → ℝ} {a g : Path}

theorem State.scaled_advection (hu : α < 2)
    (H : State α b δ f γ M d K a g) {t : ℝ} (ht : t ∈ Icc 0 (Scales.T b)) :
    Transport α (Scales.T b) ((δ^α) • g) (fun s => PeriodicYoung.stream α δ (a s)) t := by
  let c := δ^α
  intro x
  have h := (H.rough t ht x).const_mul c
  rw [velocity_as_potential hu.le (GlobalEnergy.smul_reg (H.regular t ht) (δ^α))] at h
  change HasDerivWithinAt _ (-(fderiv ℝ (c • g t) x _)) _ _
  rw [fderiv_const_smul_field]
  change HasDerivWithinAt _ (-(c * fderiv ℝ (g t) x _)) _ _
  rw [← mul_neg]
  exact h

theorem State.smooth_time (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hc : OnCell (Scales.T b) δ a) (H : State α b δ f γ M d K a g) :
    Continuous (fun t : Icc (0:ℝ) (Scales.T b) =>
      (⟨g t,H.regular t t.property⟩ : Smooth)) := by
  let c := δ^α
  have hpos : 0 < c := Real.rpow_pos_of_pos hδ _
  let Φ := fun t => PeriodicYoung.stream α δ (a t)
  obtain ⟨A,hA⟩ := hc.mass
  obtain ⟨h₁,h₂,hE⟩ := PeriodicYoung.stream_uniform ha hu hδ hd hc.integrable hA
  have hr (t) (ht : t ∈ Icc 0 (Scales.T b)) : SmoothPeriodic ((c • g) t) :=
    GlobalEnergy.smul_reg (H.regular t ht) c
  have hb (t) (ht : t ∈ Icc 0 (Scales.T b)) (i : ℕ) (hi : i ≤ 5) (z : Point) :
      ‖iteratedFDeriv ℝ i ((c • g) t) z‖ ≤ ‖c‖ * (M / δ^5) := by
    change ‖iteratedFDeriv ℝ i (fun x => c • g t x) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      (((H.regular t ht).1.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞)).contDiffAt), norm_smul]
    exact mul_le_mul_of_nonneg_left (remove_scale hδ hd hi (H.fifth t ht i hi z)) (norm_nonneg _)
  have he (t) (ht : t ∈ Icc 0 (Scales.T b)) : Transport α (Scales.T b) (c • g) Φ t :=
    H.scaled_advection hu ht
  have hc' : COne (Scales.T b) (c • g) := H.joint.const_smul c
  exact ((rapid_transport (Φ := Φ) (B := ‖c‖ * (M / δ^5)) ha hu.le (Scales.T_pos b) hc'
    hr hb (fun t ht => ⟨h₁ t ht,h₂ t ht⟩) hE he).unscale hpos).continuous
      (Scales.T_pos b) H.joint H.regular

end GsqgSingular.FirstProfile
