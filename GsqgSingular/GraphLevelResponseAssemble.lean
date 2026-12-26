/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseSymmetry
public import GsqgSingular.GraphLevelResponseContinuous
public import GsqgSingular.GraphLevelResponseSpeed

@[expose] public section

/-!
# Combining separate estimates for the carrier and its correction
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip Hermitian)

variable {S ε : ℝ} {μ : Measure ℝ} {W : Weights (J S)}
    {m n N : ℕ} {hN : 0 < N} {u v : Strip W μ ε m}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

theorem hermitian_add [μ.IsNegInvariant] (hu : Hermitian u) (hv : Hermitian v) :
    Hermitian (u+v) := by
  have hn := (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (coeff_add u v)
  filter_upwards [hu,hv,coeff_add u v,hn] with k h₁ h₂ h₃ h₄
  intro t y
  rw [h₄,h₃,Pi.add_apply,Pi.add_apply,add_apply,add_apply,value_add,value_add,
    Pi.add_apply,Pi.add_apply,h₁,h₂,map_add]

theorem OddAt.add [μ.IsNegInvariant] {t : J S} (hu : OddAt u t) (hv : OddAt v t) :
    OddAt (u+v) t := by
  have hn := (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (coeff_add u v)
  filter_upwards [hu,hv,coeff_add u v,hn] with k h₁ h₂ h₃ h₄
  intro y hy
  rw [h₄,h₃,Pi.add_apply,Pi.add_apply,add_apply,add_apply,value_add,value_add,
    Pi.add_apply,Pi.add_apply,h₁ y hy,h₂ y hy,neg_add]

theorem startWeight_add {g g' : ℤ → Jet (domain ε) n}
    (hg : Summable (startWeight N n g)) (hg' : Summable (startWeight N n g')) :
    Summable (startWeight N n (g+g')) ∧
    ∑' i, startWeight N n (g+g') i ≤
      (∑' i, startWeight N n g i) + ∑' i, startWeight N n g' i := by
  have he (i : ℤ) :
      startWeight N n (g+g') i ≤ startWeight N n g i + startWeight N n g' i := by
    unfold startWeight
    rw [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun i => by unfold startWeight; positivity) he
    (hg.add hg')
  refine ⟨hs,?_⟩
  rw [← hg.tsum_add hg']
  exact hs.tsum_le_tsum he (hg.add hg')

theorem initial_sum (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    {l B C : ℝ} (hl : 0 < l)
    {w z : Strip W (Mixed.first N hN) ε m} {g g' : ℤ → Jet (domain ε) n}
    (hw : InitialJet h w n g) (hz : InitialJet h z n g')
    (hg : Summable (startWeight N n g)) (hb : ∑' i, startWeight N n g i ≤ B)
    (hg' : Summable (startWeight N n g')) (hc : ∑' i, startWeight N n g' i ≤ C) :
    Estimates.Bounded (Estimates.domain ε) n ((2*(1+l))^n * (B+C))
      (Estimates.rescale (shifted S (column h (w+z) 0)) (-S) l) := by
  obtain ⟨hs,ht⟩ := startWeight_add hg hg'
  exact (hw.add hz).bound he he' hl hs (ht.trans (add_le_add hb hc))

end GsqgSingular.GraphLevel.ErrorMode.Time
