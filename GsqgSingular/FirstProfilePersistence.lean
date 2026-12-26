/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTime
public import GsqgSingular.FirstProfileStream
public import GsqgSingular.FirstProfileCapEvolution

@[expose] public section

/-!
# Persistence on the whole interval with an exterior stream

A C¹ solution with five bounded spatial derivatives and smooth periodic
initial value has smooth spatial slices. Only uniform spatial derivative
bounds are needed for the exterior stream.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set UniformDecay Synthesis
open scoped ContDiff

variable {S α t B : ℝ} {θ Φ : Path}

def Transport (α S : ℝ) (θ Φ : Path) (t : ℝ) :=
  ∀ x, HasDerivWithinAt (fun r => θ r x)
    (-(fderiv ℝ (θ t) x (rotatedGradient (potential α (θ t)) x + rotatedGradient (Φ t) x)))
      (Icc 0 S) t

theorem coeff_eq (hu : α ≤ 2) (hS : 0 < S) (ht : t ∈ Icc 0 S)
    (hc : COne S θ) (hg : ContDiff ℝ 1 (θ t)) (hp : Periodic (θ t))
    (hm : Cap.Moment (fourier (θ t)) 2)
    (hs : ContDiff ℝ 1 (potential α (θ t))) (hΦ : SmoothPeriodic (Φ t))
    (hd : Transport α S θ Φ t) (k : Mode) :
    fourier (time S θ t) k = Cap.rhsTotal α (fourier (Φ t)) (fourier (θ t)) k := by
  have h₁ : Summable fun k => Decay.weight k * ‖fourier (θ t) k‖ := by
    simpa only [Cap.Moment,pow_one] using hm.mono (by decide : 1 ≤ 2)
  have h₂ : Summable fun k => Decay.weight k * ‖fourier (Φ t) k‖ := by
    simpa only [pow_one] using moments hΦ 1
  have ha := transport_hasSum hu hg hp (gradient_continuous hs)
    (gradient_periodic (realSeries_periodic _)) (active_law hu hs hm.norm) h₁ k
  have hΦ' : ContDiff ℝ 1 (Φ t) := hΦ.1.of_le (by simp)
  have he := transport_hasSum (le_refl 2) hg hp (gradient_continuous hΦ')
    (gradient_periodic hΦ.2) (exterior_law hΦ' hΦ.2) h₂ k
  have hv := hg.continuous_fderiv one_ne_zero
  let u := rotatedGradient (potential α (θ t))
  let v := rotatedGradient (Φ t)
  have htime : time S θ t = fun x =>
      -(fderiv ℝ (θ t) x (u x)) + -(fderiv ℝ (θ t) x (v x)) := by
    funext x
    have hh := ((hc.time_deriv ht x).derivWithin (uniqueDiffOn_Icc hS t ht)).symm.trans
      ((hd x).derivWithin (uniqueDiffOn_Icc hS t ht))
    rw [hh,map_add,neg_add]
  rw [htime,FourierDeriv.fourier_add (f := fun x => -(fderiv ℝ (θ t) x (u x)))
    (g := fun x => -(fderiv ℝ (θ t) x (v x)))
    (hv.clm_apply (gradient_continuous hs)).neg
    (hv.clm_apply (gradient_continuous hΦ')).neg,Cap.rhsTotal,rhs,rhs,ha.tsum_eq,he.tsum_eq]

theorem persistence (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hc : COne S θ)
    (hg : ∀ t ∈ Icc 0 S, ContDiff ℝ (5 : ℕ) (θ t))
    (hp : ∀ t ∈ Icc 0 S, Periodic (θ t))
    (hb : ∀ t ∈ Icc 0 S, ∀ i ≤ 5, ∀ z, ‖iteratedFDeriv ℝ i (θ t) z‖ ≤ B)
    (hi : SmoothPeriodic (θ 0))
    (hs : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (potential α (θ t)))
    (hΦ : ∀ t ∈ Icc 0 S, SmoothPeriodic (Φ t))
    (hE : ∀ i : ℕ, ∃ A : ℝ, ∀ t ∈ Icc 0 S, ∀ z, ‖iteratedFDeriv ℝ i (Φ t) z‖ ≤ A)
    (hd : ∀ t ∈ Icc 0 S, Transport α S θ Φ t) :
    ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t) := by
  let a := fun t => fourier (θ t)
  let b := fun t => fourier (Φ t)
  have h₁ (t) (ht : t ∈ Icc 0 S) : Cap.Moment (a t) 2 := moment_summable (n := 2) (hg t ht) (hp t ht) (hb t ht)
  have h₂ (t) (ht : t ∈ Icc 0 S) := coeff_eq hu hS ht hc ((hg t ht).of_le (by norm_num)) (hp t ht)
    (h₁ t ht) (hs t ht) (hΦ t ht) (hd t ht)
  have h₃ (t) (ht : t ∈ Icc 0 S) k : HasDerivWithinAt (fun s => a s k)
      (Cap.rhsTotal α (b t) (a t) k) (Icc 0 S) t :=
    (hc.coeff_deriv hS k ht).congr_deriv (h₂ t ht k)
  obtain ⟨C,hC⟩ := hc.coeff_bound hS
  have h₄ (t) (ht : t ∈ Icc 0 S) k : ‖Cap.rhsTotal α (b t) (a t) k‖ ≤ C :=
    (congrArg (fun z : ℂ => ‖z‖) (h₂ t ht k)).symm.trans_le (hC t ht k)
  have h₅ (t) (ht : t ∈ Icc 0 S) k : ‖a t k‖ ≤ major 2 B k :=
    norm_major (n := 2) (hg t ht) (hp t ht) (hb t ht) k
  have h₆ : ∃ A, ∀ t ∈ Icc 0 S, Cap.moment (a t) 2 ≤ A := by
    refine ⟨∑' k, major 2 B k, fun t ht => ?_⟩
    exact Summable.tsum_le_tsum (moment_major (n := 2) (hg t ht) (hp t ht) (hb t ht))
      (h₁ t ht) (summable_major 2 B)
  have h₇ (j : ℕ) : ∃ A, ∀ t ∈ Icc 0 S, Cap.moment (b t) j ≤ A := by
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
  have h := Cap.rapid (a := a) (b := b) hα hu (moments hi) h₁
    (fun t ht => moments (hΦ t ht)) (fun _ _ => fourier_symmetric _) h₃
    (summable_major 2 B) h₅ h₄ h₆ h₇
  intro t ht
  refine smooth_of_moments (hc.continuous ht) (hp t ht) (Cap.moments_of_rapid ?_)
  intro m
  obtain ⟨K,_,hK⟩ := h m
  exact ⟨K,hK t ht⟩

end GsqgSingular.FirstProfile
