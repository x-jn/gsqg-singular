/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagate
public import GsqgSingular.OffPropagateInhomogeneous

@[expose] public section

/-! # Uniform control of self-interaction as α tends to two -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

open Exterior

variable {α T t s : ℝ} {p : Path} {v : Velocity} {m : ℕ} {M N D : ℝ}

theorem Advected.integralCost_mono (h : Advected α T p v) (ha : 1 < α) (hu : α ≤ 2)
    (hM : 0 ≤ M) (m : ℕ) (hs : s ∈ Icc 0 t) (ht : t ∈ Icc 0 T) :
    integralCost α m M p s ≤ integralCost α m M p t := by
  have hb : budget α p s ≤ budget α p t :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (h.budget_valid ha hu ht)
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_right hs.2 (mul_nonneg (priceConstant_pos m).le hM))

/-- A bound on the order m+1 energy is used only after multiplication
by 2-α. At α=2 the corresponding error vanishes identically. -/
theorem Advected.additive_estimate (h : Advected α T p v) (ha : 1 < α) (hu : α ≤ 2)
    (ht : t ∈ Icc 0 T) (hM : ∀ s ∈ Icc 0 t, extPrice m (v s) ≤ M)
    (hD : ∀ s ∈ Icc 0 t, (2-α) * 4^m * hsEnergy (m+1) (fourier (p s)) ≤ D) :
    hsEnergy m (fourier (p 0)) * Real.exp (-(t * (priceConstant m * M))) -
        D * budget α p t ≤ hsEnergy m (fourier (p t)) ∧
    hsEnergy m (fourier (p t)) ≤ (hsEnergy m (fourier (p 0)) +
        D * budget α p t) * Real.exp (t * (priceConstant m * M)) := by
  have h₀ := left_mem_Icc.mpr ht.1
  have hM₀ := (extPrice_nonneg _ _).trans (hM 0 h₀)
  have hD₀ : 0 ≤ D := (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by positivity : (0:ℝ) ≤ 4^m))
    (energy_nonneg _ _)).trans (hD 0 h₀)
  have hE : ContinuousOn (fun r => hsEnergy m (fourier (p r))) (Icc 0 t) := fun _ hs =>
    (h.hs_derivative hu m (Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  refine comparison_additive ht.1 (mul_nonneg (priceConstant_pos m).le hM₀) hD₀ hE
    ((Wiener.continuousOn ha hu h.1).mono (Icc_subset_Icc_right ht.2))
    (fun _ => ENNReal.toReal_nonneg) ?_
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hr := h.regular hs'
  obtain ⟨hv,hp,_⟩ := h.2 s hs'
  refine ⟨_,(h.hs_derivative hu m hs').hasDerivAt
    (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)),(abs_add_le _ _).trans ?_⟩
  rw [add_comm |energyRate _ _ _|]
  exact add_le_add
    ((external_refined m hr hv hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hM s (Ioo_subset_Icc_self hs)) (priceConstant_pos m).le) (energy_nonneg _ _)))
    ((endpoint_rate ha hu m hr).trans (mul_le_mul_of_nonneg_right
      (hD s (Ioo_subset_Icc_self hs)) ENNReal.toReal_nonneg))

/-- For a fixed order, the sole loss beyond the passive transport
comparison is proportional to 2-α with one extra initial derivative.
The coefficient uses only the scalar Wiener integral and two exterior
Fourier bounds at the indicated orders. -/
theorem Advected.endpoint_estimate (h : Advected α T p v) (ha : 1 < α) (hu : α ≤ 2)
    (ht : t ∈ Icc 0 T)
    (hM : ∀ s ∈ Icc 0 T, extPrice m (v s) ≤ M)
    (hN : ∀ s ∈ Icc 0 T, extPrice (m+1) (v s) ≤ N) :
    let L := (2-α) * 4^m * (hsEnergy (m+1) (fourier (p 0)) *
      Real.exp (integralCost α (m+1) N p t)) * budget α p t
    hsEnergy m (fourier (p 0)) * Real.exp (-(t * (priceConstant m * M))) -
        L ≤ hsEnergy m (fourier (p t)) ∧
    hsEnergy m (fourier (p t)) ≤ (hsEnergy m (fourier (p 0)) +
        L) * Real.exp (t * (priceConstant m * M)) := by
  have hN₀ := (extPrice_nonneg _ _).trans (hN t ht)
  dsimp only
  refine h.additive_estimate ha hu ht
    (fun s hs => hM s (Icc_subset_Icc_right ht.2 hs)) (fun s hs => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hu) (by positivity))
  refine (h.energy_estimate ha hu (Icc_subset_Icc_right ht.2 hs) hN).2.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (h.integralCost_mono ha hu hN₀ (m+1) hs ht)) (energy_nonneg _ _)

/-- At α=2 the self-action makes no contribution. The bound at order
m+1 on the external field is unnecessary here. -/
theorem Advected.passive_at_two (h : Advected 2 T p v)
    (ht : t ∈ Icc 0 T) (hM : ∀ s ∈ Icc 0 t, extPrice m (v s) ≤ M) :
    hsEnergy m (fourier (p 0)) * Real.exp (-(t * (priceConstant m * M))) ≤
      hsEnergy m (fourier (p t)) ∧
    hsEnergy m (fourier (p t)) ≤
      hsEnergy m (fourier (p 0)) * Real.exp (t * (priceConstant m * M)) := by
  simpa only [zero_mul,sub_zero,add_zero] using h.additive_estimate
    (D := 0) (by norm_num) le_rfl ht hM (fun _ _ => by simp)

variable {f : Field} {u : Velocity}

theorem advected_of_solves (hu : α ≤ 2) (h : Solves α f T p u) :
    Advected α T p (fun _ _ => 0) := by
  refine ⟨⟨h.positive,h.smooth,h.periodic⟩,fun t ht =>
    ⟨contDiff_const,fun _ _ => rfl,fun x => ?_⟩⟩
  have hr := Lifetime.slice h ht
  have hv : ContDiff ℝ ∞ (u t) := h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have he := FourierUnique.velocity_unique
    (Synthesis.velocity_smooth hu hr).continuous hv.continuous
    (Synthesis.velocity_periodic _ _) (h.velocityPeriodic t ht)
    (Synthesis.velocity_law hu hr) (h.law t ht)
  rw [he,add_zero]
  exact h.transport t ht x

/-- Variation estimate for the original unforced equation. The order
m comparison has a linear endpoint factor and an order m+1 datum. -/
theorem unforced_variation (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f T p u)
    (m : ℕ) (ht : t ∈ Icc 0 T) :
    |hsEnergy m (fourier (p t)) - hsEnergy m (fourier f)| ≤
      (2-α) * 4^m * (hsEnergy (m+1) (fourier f) *
        Real.exp (4^(m+1) * budget α p t)) * budget α p t := by
  have hz (n : ℕ) : extPrice n (fun _ => 0) ≤ 0 := by
    simp [extPrice,fourier]
  have h' := (advected_of_solves hu h).endpoint_estimate ha hu ht
    (fun _ _ => hz m) (fun _ _ => hz (m+1))
  simp only [integralCost,h.initial,mul_zero,add_zero,neg_zero,Real.exp_zero,mul_one] at h'
  apply abs_le.mpr
  constructor <;> linarith only [h'.1,h'.2]

end GsqgSingular.OffCenter
