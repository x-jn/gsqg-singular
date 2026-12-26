/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlane
public import GsqgSingular.OldFieldPlaneWave
public import GsqgSingular.FirstProfileAssembly

@[expose] public section

/-!
# Passage to the plane for the plateau matrix

Only equality on the central box and a global bound on the scalars
are used. The period and the amplitude both enter the physical
Fourier multiplier before the comparison.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology Real
namespace GsqgSingular.OldField
open MovingFrame PV Synthesis

variable {α A P δ : ℝ} {f g : Field}

theorem central_error (ha : 1 < α) (hu : α < 2) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P δ : ℝ} {f g : Field}, 4 ≤ P → 0 < δ →
      SmoothPeriodic f → (∀ y, |f y| ≤ A) → Uniform A g → Flat g 0 →
      (∀ z : Point, ‖z‖ ≤ P/4 → f (δ • z) = g z) →
      ‖FirstProfile.jac α (δ^α • f) - fderiv ℝ (safe α g) 0‖ ≤ C*(P/4)^(1-α) := by
  obtain ⟨C,hC,h⟩ := physical_estimate ha hu
  have hm := farMass_pos ha (show (0:ℝ) < 1 by norm_num)
  refine ⟨C*(2+2*A*farMass α 1),by positivity,?_⟩
  intro P δ f g hP hδ hf hf' hg h₀ heq
  let e : Point := (1,0)
  have he : dot e e = 1 := by norm_num [e,dot]
  have hr (y : Point) : rotation e y = y := by simp [e,rotation_apply]
  have ht (y : Point) : transpose e y = y := by simp [e,transpose_apply,dot,J_apply]
  let q := f ∘ ⇑(δ • rotation e : Mat)
  let R := P/4
  have hR : 1 ≤ R := by unfold R; linarith
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hq (z : Point) (hz : ‖z‖ ≤ R) : q z = g z := by
    simpa only [q,Function.comp_apply,mat_smul_apply,hr] using heq z hz
  have hq' : Flat q 0 := by
    intro y hy
    rw [sub_zero] at hy
    rw [hq y ((norm_le_radius y).trans (hy.trans (by linarith))), hq 0 (by simpa using hR'.le)]
    exact h₀ _ (by simpa using hy)
  have hW : Window A R (R^(1-α)) q g (Metric.closedBall 0 R) 0 := by
    refine Window.box (hf.1.continuous.comp (δ • rotation e : Mat).continuous).measurable
      hg.measurable (fun _ => hf' _) hg.bound hR' (by positivity) ?_ (by simp)
    have hh : EqOn (fun y => (q y - g y)^2) (fun _ => (0 : ℝ)) (Metric.closedBall 0 R) := by
      intro y hy
      simp [hq y (mem_closedBall_zero_iff.mp hy)]
    rw [setIntegral_congr_fun measurableSet_closedBall hh,integral_zero]
    exact sq_nonneg _
  have hJ : fderiv ℝ (scaled δ e 0 (δ^α • velocity α f)) 0 =
      FirstProfile.jac α (δ^α • f) := by
    have hs : ContDiff ℝ ∞ (δ^α • velocity α f) :=
      contDiff_const.smul (velocity_smooth hu.le hf)
    rw [scaled_fderiv hδ hs,map_zero,sub_zero,
      FirstProfile.jac,GlobalEnergy.velocity_smul hu.le hf]
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,ht,hr]
  have hμ : δ^α * δ^(-α) = 1 := by
    rw [← Real.rpow_add hδ,add_neg_cancel,Real.rpow_zero]
  have h' := (h hδ (Real.rpow_nonneg hδ.le α) he hf hW hR hq' h₀).2
  have htail : farMass α R = farMass α 1 * R^(1-α) := by
    unfold farMass
    rw [Real.one_rpow]
    ring
  rw [hJ,hμ,one_smul,one_mul,(h₀.plane ha hu hg.measurable hg.bound).2.fderiv_eq,htail] at h'
  exact h'.trans_eq (by unfold R; ring)

end GsqgSingular.OldField
end
