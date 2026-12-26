/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyFirst
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Removal of the first-strip scalar cutoff

The truncated scalar is supported in the central cell. Its Fourier
coefficients on that cell equal those of the smooth younger source
under the vertical support hypothesis.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C first B S γ β : ℝ} {n : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {hα : 1 < α} {hu : α < 2} {F P : Path}

theorem source_eqOn {t : ℝ}
    (h : ∀ x ∈ cell, TrialYoung.younger hα hu.le B n z 0 t x ≠ 0 →
      |x.2| ≤ 2*γ*first) :
    EqOn (TrialYoung.initialData hα hu.le B n γ z t)
      (TrialYoung.younger hα hu.le B n z 0 t) cell := by
  intro x hx
  by_cases h0 : TrialYoung.younger hα hu.le B n z 0 t x = 0
  · simp [TrialYoung.initialData,TrialYoung.restrict,Set.indicator,h0]
  · have hm : x ∈ TrialYoung.rect Real.pi (2*γ*first) :=
      (TrialYoung.rect_mem _).mpr ⟨abs_le.mpr ⟨hx.1.1,hx.2.1⟩,h x hx h0⟩
    exact indicator_of_mem hm _

theorem source_velocity {t : ℝ}
    (h : ∀ x ∈ cell, TrialYoung.younger hα hu.le B n z 0 t x ≠ 0 →
      |x.2| ≤ 2*γ*first) :
    Synthesis.velocity α (TrialYoung.initialData hα hu.le B n γ z t) =
    Synthesis.velocity α (TrialYoung.younger hα hu.le B n z 0 t) := by
  have he : fourier (TrialYoung.initialData hα hu.le B n γ z t) =
      fourier (TrialYoung.younger hα hu.le B n z 0 t) := by
    funext k
    unfold fourier
    congr 1
    refine setIntegral_congr_fun (show MeasurableSet cell from measurableSet_Icc) ?_
    intro x hx
    have hx' : TrialYoung.initialData hα hu.le B n γ z t x =
        TrialYoung.younger hα hu.le B n z 0 t x := source_eqOn (hu := hu) h hx
    exact congrArg (fun v : ℝ => (v : ℂ) * Complex.exp
      (-Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))) hx'
  have hc (d : Mode → ℝ) :
      Synthesis.coeff α (TrialYoung.initialData hα hu.le B n γ z t) d =
        Synthesis.coeff α (TrialYoung.younger hα hu.le B n z 0 t) d := by
    funext k
    rw [Synthesis.coeff,Synthesis.coeff,he]
  funext x
  rw [Synthesis.velocity,Synthesis.velocity,hc,hc]

theorem first_test {f : Field} (hf : 0 < first) (hf' : first ≤ 1)
    (h : ∀ y : Point, 23/20*first ≤ |y.2| → |y.2| ≤ Real.pi → f y = 0)
    (x : Point) (hx : x ∈ TrialGap.test) :
    f (TrialGap.axes (1,0) first x) = 0 := by
  have hy : 3/2 ≤ x.2 := hx.2.1
  have hy' : x.2 ≤ 2 := hx.2.2
  have he : |(TrialGap.axes (1,0) first x).2| = first * x.2 := by
    simp [TrialGap.axes_apply,MovingFrame.rotation_apply,abs_of_pos hf,
      abs_of_nonneg (by linarith : 0 ≤ x.2)]
  apply h
  · rw [he]
    nlinarith
  · rw [he]
    nlinarith [Real.pi_gt_three]

theorem seed_from_initialData (hf : 0 < first) (hf' : first ≤ 1)
    (hreg : ∀ t ∈ Icc 0 S, SmoothPeriodic (F t))
    (hc : ContinuousOn F.uncurry (Icc 0 S ×ˢ cell))
    (hp : ContinuousOn P.uncurry (Icc 0 S ×ˢ cell))
    (hd : ∀ t ∈ Ioo 0 S, ∀ x ∈ cell, HasDerivAt (fun r => F r x) (P t x) t)
    (h₀ : (Schauder.profile z 0).val = F 0)
    (hsupp : ∀ t ∈ Ioo 0 S, ∀ x ∈ cell, TrialYoung.younger hα hu.le B n z 0 t x ≠ 0 →
      |x.2| ≤ 2*γ*first)
    (hmodel : ∀ t ∈ Ioo 0 S, ∀ x, P t x + fderiv ℝ (F t) x
      (GlobalEnergy.active α (Schauder.amplitude z 0)
        (Synthesis.velocity α (TrialYoung.initialData hα hu.le B n γ z t)) (F t) x) = 0)
    (hb : ∀ t ∈ Icc 0 S, GlobalEnergy.SupBound first 4 (F t) (Q b 0 ^ β))
    (hz : ∀ t ∈ Icc 0 S, ∀ x : Point, 23/20*first ≤ |x.2| → |x.2| ≤ Real.pi → F t x = 0) :
    Seed hα hu B S β n z F P := by
  refine ⟨hreg,hc,hp,hd,h₀,?_,hb,fun t ht => first_test hf hf' (hz t ht)⟩
  intro t ht x
  rw [← source_velocity (hu := hu) (hsupp t ht)]
  exact hmodel t ht x

end GsqgSingular.RecoveryEnergy
