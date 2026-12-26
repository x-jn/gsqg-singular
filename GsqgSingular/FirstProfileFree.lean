/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSmoothTime
public import GsqgSingular.FirstProfileInput
public import GsqgSingular.FirstProfileSeed
public import GsqgSingular.GraphLevelSolution
public import GsqgSingular.ModeRegularity
public import GsqgSingular.GlobalEnergyMargin

@[expose] public section

/-!
# The first strip with an empty younger sum

At truncation zero the external scalar vanishes. The closed-slab
coefficient equations improve temporal regularity to all orders
for the very same scalar and its canonical velocity.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory Synthesis Scales FrameChain
open scoped Real ContDiff

variable {α S δ b M γ f c C : ℝ} {θ g a : Path}
  {v : WaveBounds} {J : ℕ → ℝ} {Ω : ℕ → Schauder.Window}

theorem solves_of_rapid (hu : α ≤ 2) (hS : 0 < S) (hc : COne S θ)
    (hr : ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t)) (hh : UniformRapid S θ)
    (ht : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => θ r x)
      (-(fderiv ℝ (θ t) x (velocity α (θ t) x))) (Icc 0 S) t) :
    Solves α (θ 0) S θ (fun t => velocity α (θ t)) := by
  let d := fun t => fourier (θ t)
  have ho : Galerkin.ODE α S d := by
    intro t h k
    have hd : UniformDecay.time S θ t = fun x =>
        -(fderiv ℝ (θ t) x (velocity α (θ t) x)) :=
      funext fun x => (ht t h x).derivWithin (uniqueDiffOn_Icc hS t h)
    refine (hc.coeff_deriv hS k h).congr_deriv ?_
    rw [hd]
    exact Interaction.fourier_transport (hr t h) (velocity_smooth hu (hr t h))
      (velocity_periodic _ _) (velocity_law hu (hr t h)) k
  have hs := Galerkin.solves_of_modes (a := d) hu hS (hr 0 ⟨le_rfl,hS.le⟩) rfl
    (fun _ _ => fourier_symmetric _) hh ho
  exact Lifetime.congr hs (fun _ h => (Synthesis.inversion (hr _ h)).symm)
    (fun _ h => congrArg (velocity α) (Synthesis.inversion (hr _ h)).symm)

theorem no_younger (ha : 1 < α) (hu : α ≤ 2) (B γ : ℝ)
    (x : TrialUpdate.Trials Ω α b δ c C) :
    TrialYoung.initialData ha hu B 0 γ x = 0 := by
  funext t z
  simp [TrialYoung.initialData, TrialYoung.restrict, Set.indicator, TrialYoung.younger,
    TrialYoung.tail]

theorem State.scaled_rapid (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (ha₀ : OnCell (T b) δ a) (H : State α b δ f γ M v J a g) :
    UniformRapid (T b) ((δ^α) • g) := by
  let d := δ^α
  let Φ := fun t => PeriodicYoung.stream α δ (a t)
  obtain ⟨A,hA⟩ := ha₀.mass
  obtain ⟨h₁,h₂,hE⟩ := PeriodicYoung.stream_uniform ha hu hδ hd ha₀.integrable hA
  have hr (t) (ht : t ∈ Icc 0 (T b)) : SmoothPeriodic ((d • g) t) :=
    GlobalEnergy.smul_reg (H.regular t ht) d
  have hb (t) (ht : t ∈ Icc 0 (T b)) (i : ℕ) (hi : i ≤ 5) (z : Point) :
      ‖iteratedFDeriv ℝ i ((d • g) t) z‖ ≤ ‖d‖ * (M / δ^5) := by
    change ‖iteratedFDeriv ℝ i (fun x => d • g t x) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      (((H.regular t ht).1.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞)).contDiffAt),norm_smul]
    exact mul_le_mul_of_nonneg_left (remove_scale hδ hd hi (H.fifth t ht i hi z)) (norm_nonneg _)
  exact rapid_transport (θ := d • g) (Φ := Φ) (B := ‖d‖ * (M / δ^5))
    ha hu.le (T_pos b) (H.joint.const_smul d) hr hb
    (fun t ht => ⟨h₁ t ht,h₂ t ht⟩) hE (fun _ ht => H.scaled_advection hu ht)

theorem State.unforced (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (H : State α b δ f γ M v J 0 g) :
    Solves α (δ^α • g 0) (T b) (δ^α • g)
      (fun t => velocity α (δ^α • g t)) := by
  let d := δ^α
  have hc : OnCell (T b) δ 0 := by
    refine ⟨fun _ _ => ?_,fun _ _ _ _ h => False.elim (h rfl),0,?_⟩
    · exact integrable_zero Point ℝ (volume.restrict cell)
    · intro t _
      simp
  have hr (t) (ht : t ∈ Icc 0 (T b)) : SmoothPeriodic ((d • g) t) :=
    GlobalEnergy.smul_reg (H.regular t ht) d
  refine solves_of_rapid (θ := d • g) hu.le (T_pos b) (H.joint.const_smul d) hr
    (H.scaled_rapid ha hu hδ hd hc) ?_
  intro t ht x
  have hzero : SmoothPeriodic 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  have h := (H.true_velocity t ht 0 hzero Filter.EventuallyEq.rfl x).const_mul d
  rw [GlobalEnergy.velocity_zero hu.le,Pi.zero_apply,add_zero] at h
  change HasDerivWithinAt _ (-(fderiv ℝ (d • g t) x _)) _ _
  rw [fderiv_const_smul_field]
  change HasDerivWithinAt _ (-(d * fderiv ℝ (g t) x _)) _ _
  rw [← mul_neg]
  exact h

def datum (α δ : ℝ) (g : Path) := GsqgSingular.center (δ^α • g 0)

def centeredPath (α δ : ℝ) (g : Path) : Path :=
  fun t x => (δ^α • g t) x - mean (δ^α • g 0)

def fullVelocity (α δ : ℝ) (g : Path) : Velocity :=
  fun t => velocity α (δ^α • g t)

theorem State.physical_solution (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (H : State α b δ f γ M v J 0 g) :
    Datum (datum α δ g) ∧ Function.Even (datum α δ g) ∧
    Solves α (datum α δ g) (T b) (centeredPath α δ g) (fullVelocity α δ g) ∧
    ∀ t ∈ Icc 0 (T b), centeredPath α δ g t 0 - centeredPath α δ g t (0,π) = δ^α := by
  obtain ⟨hf,hs⟩ := GraphLevel.centered_solution (H.unforced ha hu hδ hd)
  refine ⟨hf,?_,hs,?_⟩
  · intro x
    change δ^α * g 0 (-x) - _ = δ^α * g 0 x - _
    rw [H.even 0 ⟨le_rfl,(T_pos b).le⟩ x]
  intro t ht
  have h₀ := H.plateau t ht 0 (by change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity)
  have h₁ := H.outside t ht (0,π)
    (by change _ ≤ |π|; rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
    (abs_of_pos Real.pi_pos).le
  change δ^α * g t 0 - _ - (δ^α * g t (0,π) - _) = _
  rw [h₀,h₁]
  ring

end GsqgSingular.FirstProfile
