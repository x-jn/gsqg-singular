/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTransport
public import GsqgSingular.FirstProfileJets

@[expose] public section

/-!
# Full-interval spatial regularity and the true velocity equation
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set GraphLevel FirstScale
open Synthesis (rotatedGradient)
open scoped Real ContDiff

variable {α P T e f δ a B : ℝ} {p : ℝ → ℝ} {Z : Event → ℝ} {Φ Ψ : Path}

theorem smooth_of_scale (ha : a ≠ 0) {g : Field} (h : SmoothPeriodic (a • g)) :
    SmoothPeriodic g := by
  have hs := h.1.const_smul a⁻¹
  refine ⟨?_,fun x k => mul_left_cancel₀ ha (h.2 x k)⟩
  have he : (fun z => a⁻¹ • (a • g) z) = g :=
    funext fun z => inv_smul_smul₀ ha (g z)
  rwa [he] at hs

theorem true_transport {g : Path} {t : ℝ} (ha : a ≠ 0) (hu : α ≤ 2)
    (hr : SmoothPeriodic (a • g t)) (hd : Transport α T (a • g) Φ t) (x : Point) :
    HasDerivWithinAt (fun r => g r x)
      (-(fderiv ℝ (g t) x (Synthesis.velocity α (a • g t) x + rotatedGradient (Φ t) x)))
      (Icc 0 T) t := by
  have h := (hd x).const_mul a⁻¹
  rw [Synthesis.velocity_as_potential hu hr]
  change HasDerivWithinAt (fun r => a⁻¹ * (a * g r x))
    (a⁻¹ * (-(fderiv ℝ (a • g t) x
      (rotatedGradient (Synthesis.potential α (a • g t)) x + rotatedGradient (Φ t) x))))
      (Icc 0 T) t at h
  rw [fderiv_const_smul_field] at h
  change HasDerivWithinAt (fun r => a⁻¹ * (a * g r x)) (a⁻¹ * (-(a * _))) _ _ at h
  simp only [inv_mul_cancel_left₀ ha,mul_neg] at h
  exact h

/-- The exterior extension need only agree in velocity on the transition
bands. Its values away from these bands do not affect the transport law. -/
theorem all_time (ha : 1 < α) (hu : α < 2)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (hf : 0 < f)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    {N : ℕ} (hN : f*P = 2*π*N)
    (hper : ∀ s ∈ Icc (-T) 0, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((s,x),y)) (2*π*N))
    (hreg : ∀ t ∈ Icc 0 T, ContDiff ℝ (5:ℕ) (scalar hP T f δ p Z t))
    (hB : ∀ t ∈ Icc 0 T, ∀ i ≤ 5, ∀ z, ‖iteratedFDeriv ℝ i (scalar hP T f δ p Z t) z‖ ≤ B)
    (hi : ContDiff ℝ ∞ (scalar hP T f δ p Z 0))
    (hΦ : ∀ t ∈ Icc 0 T, SmoothPeriodic (Φ t))
    (hE : ∀ i : ℕ, ∃ A : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ i (Φ t) z‖ ≤ A)
    (hd : ∀ t ∈ Icc 0 T, ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      DifferentiableAt ℝ (Ψ t) z ∧ rotatedGradient (Φ t) (δ • z) = δ • rotatedGradient (Ψ t) z)
    (he : ∀ t ∈ Icc 0 T, GraphEquation (Icc (-T) 0) e (onPeriod P (periodicKernel α δ)) p
      (fun _ => f) Z (t-T) 1 0 (Ψ t)) :
    let g := scalar hP T f δ p Z
    ∀ t ∈ Icc 0 T, SmoothPeriodic (g t) ∧
      ∀ x, HasDerivWithinAt (fun r => g r x)
        (-(fderiv ℝ (g t) x (Synthesis.velocity α (δ^α • g t) x + rotatedGradient (Φ t) x)))
        (Icc 0 T) t := by
  intro g
  let a := δ^α
  let F := a • g
  have h₀ : a ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hc : COne T F := (scalar_C1 hP hw hT A hn f δ).const_smul a
  have hp (t) (ht : t ∈ Icc 0 T) : Periodic (g t) :=
    scalar_period hP hδ hs hT A hN (hper _ (first_mem ht))
  have hp' (t) (ht : t ∈ Icc 0 T) : Periodic (F t) :=
    fun x k => congrArg (a • ·) (hp t ht x k)
  have hreg' (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ (5:ℕ) (F t) := (hreg t ht).const_smul a
  have hB' (t) (ht : t ∈ Icc 0 T) (i : ℕ) (hi : i ≤ 5) (z : Point) :
      ‖iteratedFDeriv ℝ i (F t) z‖ ≤ ‖a‖ * B := by
    change ‖iteratedFDeriv ℝ i (fun x => a • g t x) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      (((hreg t ht).of_le (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ (5:ℕ))).contDiffAt),
      norm_smul]
    exact mul_le_mul_of_nonneg_left (hB t ht i hi z) (norm_nonneg _)
  have hinit : SmoothPeriodic (F 0) := ⟨hi.const_smul a,hp' 0 ⟨le_rfl,hT.le⟩⟩
  have htr (t) (ht : t ∈ Icc 0 T) :
      ContDiff ℝ 1 (Synthesis.potential α (F t)) ∧ Transport α T F Φ t := by
    have hpb : Summable fun k => ‖fourier (F t) k‖ :=
      (show Cap.Moment (fourier (F t)) 2 from
        moment_summable (n := 2) (hreg' t ht) (hp' t ht) (hB' t ht)).norm
    exact transport (a := a) (t := t) (torus_kernel ha hu) hP hw hδ hs hT hf A hn
      (by rw [hN]; exact hper _ (first_mem ht)) ht (hc.continuous ht) (hp' t ht)
      hpb (hΦ t ht).2 (hd t ht) (he t ht)
  have H := persistence ha hu.le hT hc hreg' hp' hB' hinit
    (fun t ht => (htr t ht).1) hΦ hE (fun t ht => (htr t ht).2)
  exact fun t ht => ⟨smooth_of_scale h₀ (H t ht),true_transport h₀ hu.le (H t ht) (htr t ht).2⟩

end GsqgSingular.FirstProfile
