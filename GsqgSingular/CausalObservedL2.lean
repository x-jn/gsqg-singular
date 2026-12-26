/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedKernel

@[expose] public section

/-!
# Local L² control of differentiated and undifferentiated kernels

All integrals are over the physical lift. A flat core removes the
singularity. The comparison is used only in a fixed neighbourhood of
that core, and the cost of discarding everything outside is explicit.
-/

noncomputable section

open Set Metric Filter MeasureTheory
namespace GsqgSingular.Causal.Observed
open PV

variable {α γ r R B ε δ U : ℝ} {f : Field}

def radialTail (γ r : ℝ) : Field :=
  (exterior r).indicator (fun y => radius y ^ (-1-γ))

theorem radialTail_nonneg (γ r : ℝ) (y : Point) : 0 ≤ radialTail γ r y :=
  Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (radius_nonneg y) _) _

theorem radialTail_integrable (hγ : 1 < γ) (hr : 0 < r) : Integrable (radialTail γ r) :=
  (integrable_indicator_iff (exterior_measurable r)).mpr (far_integrable hγ hr)

theorem radialTail_mass (hγ : 1 < γ) (hr : 0 < r) :
    (∫ y, radialTail γ r y) = farMass γ r := by
  rw [radialTail, integral_indicator (exterior_measurable r), far_integral hγ hr]

theorem radialTail_sq (γ r : ℝ) :
    (fun y => radialTail γ r y ^ 2) = radialTail (1 + 2*γ) r := by
  funext y
  unfold radialTail
  by_cases hy : y ∈ exterior r
  · rw [indicator_of_mem hy, indicator_of_mem hy, ← Real.rpow_two,
      ← Real.rpow_mul (radius_nonneg y), show (-1-γ)*2 = -1-(1+2*γ) by ring]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, sq, zero_mul]

theorem core_compact (R : ℝ) : IsCompact (core R) := by
  refine (isCompact_closedBall (0 : Point) R).of_isClosed_subset
    (isClosed_Iic.preimage radius_continuous) ?_
  intro y hy
  exact mem_closedBall_zero_iff.mpr ((norm_le_radius _).trans hy)

theorem local_cauchy (hγ : 1 < γ) (hr : 0 < r) (R : ℝ)
    (hf : Continuous f) :
    let F := (core R).indicator (fun y => |f y|)
    Integrable (fun y => F y * radialTail γ r y) ∧
      (∫ y, F y * radialTail γ r y) ≤
        Real.sqrt (∫ y in core R, f y ^ 2) * Real.sqrt (farMass (1 + 2*γ) r) := by
  intro F
  have hγ' : 1 < 1 + 2*γ := by linarith
  have he : (fun y => F y ^ 2) = (core R).indicator (fun y => f y ^ 2) := by
    funext y
    unfold F
    by_cases hy : y ∈ core R
    · rw [indicator_of_mem hy, indicator_of_mem hy, sq_abs]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, sq, zero_mul]
  have hf' : MemLp F 2 volume := by
    rw [memLp_two_iff_integrable_sq
      (hf.abs.measurable.indicator (core_measurable R)).aestronglyMeasurable, he]
    exact ((hf.pow 2).continuousOn.integrableOn_compact (core_compact R)).integrable_indicator
      (core_measurable _)
  have hg' : MemLp (radialTail γ r) 2 volume := by
    rw [memLp_two_iff_integrable_sq (radialTail_integrable hγ hr).1, radialTail_sq]
    exact radialTail_integrable hγ' hr
  refine ⟨hf'.integrable_mul hg',?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := F) (g := radialTail γ r) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun y => show 0 ≤ F y from Set.indicator_nonneg
      (fun z _ => abs_nonneg (f z)) y))
    (Eventually.of_forall (radialTail_nonneg γ r)) (by norm_num; exact hf') (by norm_num; exact hg')
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [he, integral_indicator (core_measurable R), radialTail_sq, radialTail_mass hγ' hr] at h
  exact h

theorem localized_integral (hγ : 1 < γ) (hr : 0 < r) (hR : 0 < R) (hB : 0 ≤ B)
    (hf : Continuous f) (hz : ∀ y, radius y ≤ r → f y = 0)
    (hb : ∀ y, |f y| ≤ 1) {K : Field} (hk : ∀ y, r < radius y → |K y| ≤ B * radius y^(-1-γ)) :
    |∫ y, f y * K y| ≤ B * (Real.sqrt (∫ y in core R, f y ^ 2) *
      Real.sqrt (farMass (1 + 2*γ) r) + farMass γ R) := by
  let F := (core R).indicator (fun y => |f y|)
  obtain ⟨hi,hc⟩ := local_cauchy hγ hr R hf
  have hm (y : Point) : ‖f y * K y‖ ≤ B * (F y * radialTail γ r y + radialTail γ R y) := by
    have hn : 0 ≤ F y := Set.indicator_nonneg (fun z _ => abs_nonneg (f z)) y
    have hg := radialTail_nonneg γ r y
    have hg' := radialTail_nonneg γ R y
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : radius y ≤ r
    · rw [hz y hy, abs_zero, zero_mul]
      positivity
    have hy' := lt_of_not_ge hy
    refine (mul_le_mul_of_nonneg_left (hk y hy') (abs_nonneg _)).trans ?_
    by_cases hyR : radius y ≤ R
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hg' : F y * radialTail γ r y ≤ _) hB)
      rw [show F y = |f y| from indicator_of_mem (show y ∈ core R from hyR) _,
        radialTail, indicator_of_mem (show y ∈ exterior r from hy')]
      exact le_of_eq (by ring)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hn hg)) hB)
      rw [radialTail, indicator_of_mem (show y ∈ exterior R from lt_of_not_ge hyR)]
      exact mul_le_of_le_one_left (mul_nonneg hB (Real.rpow_nonneg (radius_nonneg y) _)) (hb y)
  have hj := radialTail_integrable hγ hR
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.add hj).const_mul B) (Eventually.of_forall hm)).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hi hj, radialTail_mass hγ hR]
  exact mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) hB

theorem sqrt_mass (hγ : 0 < γ) (hr : 0 < r) :
    Real.sqrt (farMass (1 + 2*γ) r) = Real.sqrt (2*Real.pi / (2*γ)) * r ^ (-γ) := by
  have he : farMass (1 + 2*γ) r = (2*Real.pi / (2*γ)) * (r ^ (-γ)) ^ 2 := by
    rw [farMass, ← Real.rpow_two, ← Real.rpow_mul hr.le, show -γ*2 = 1 - (1+2*γ) by ring,
      show 1+2*γ-1 = 2*γ by ring]
    ring
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem mass_mul (hU : 0 < U) (hδ : 0 < δ) :
    farMass (α + 1) (U*δ) = (2 * Real.pi / α) * U ^ (-α) * δ ^ (-α) := by
  rw [farMass, show 1 - (α+1) = -α by ring, add_sub_cancel_right, Real.mul_rpow hU.le hδ.le]
  ring

/-- Quantitative gain at the centre, from the physical local L² hypothesis. -/
theorem gradient_l2 (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ ε U : ℝ} {f : Field}, 0 < δ → 0 ≤ ε → 0 < U →
      Continuous f → (∀ y, radius y ≤ δ/2 → f y = 0) → (∀ y, |f y| ≤ 1) →
      (∫ y in core (U*δ), f y ^ 2) ≤ (δ*ε)^2 →
      ∀ i v, |∫ y, f y * entryKernel α i v y| ≤
        C * (ε + U ^ (-α)) * δ ^ (-α) * ‖v‖ := by
  obtain ⟨B,hB,hk⟩ := entryKernel_bound ha
  have hα := zero_lt_one.trans ha
  let X := Real.sqrt (2*Real.pi / (2*(α+1))) * (1/2:ℝ) ^ (-(α+1))
  let Y := 2 * Real.pi / α
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  refine ⟨B * (X+Y), by positivity, ?_⟩
  intro δ ε U f hδ hε hU hf hz hb he i v
  have hγ : 1 < α + 1 := by linarith
  have hr : 0 < δ/2 := by positivity
  have hker (y : Point) (hy : δ/2 < radius y) :
      |entryKernel α i v y| ≤ B * ‖v‖ * radius y ^ (-1 - (α+1)) := by
    rw [show -1-(α+1) = -2-α by ring]
    exact (hk _ _ _ (hr.trans hy)).trans_eq (by ring)
  refine (localized_integral hγ hr (mul_pos hU hδ) (by positivity) hf hz hb hker).trans ?_
  have hroot := (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (mul_nonneg hδ.le hε))
  rw [sqrt_mass (zero_lt_one.trans hγ) hr, mass_mul hU hδ,
    show δ/2 = (1/2) * δ by ring, Real.mul_rpow (by norm_num) hδ.le]
  have hscale : δ * δ ^ (-(α+1)) = δ ^ (-α) := by
    rw [mul_comm, ← Real.rpow_add_one hδ.ne', show -(α+1)+1 = -α by ring]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hroot (by positivity)) le_rfl) (by positivity)).trans ?_
  calc
    _ = B * (X*ε + Y*U^(-α)) * δ^(-α) * ‖v‖ := by
      unfold X Y
      linear_combination B * ‖v‖ * ε * Real.sqrt (2*Real.pi / (2*(α+1))) *
        (1/2:ℝ)^(-(α+1)) * hscale
    _ ≤ _ := by
      have h1 := mul_nonneg hX.le (Real.rpow_nonneg hU.le (-α))
      have h2 := mul_nonneg hY.le hε
      rw [mul_assoc B (X+Y)]
      gcongr
      linarith only [h1,h2]

end GsqgSingular.Causal.Observed
