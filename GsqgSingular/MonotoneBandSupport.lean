/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandProfile
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Full support of the smooth strip density

A density formed from the bump has exactly the same null sets on the
strip as restricted Lebesgue measure. Continuity therefore recovers
the two endpoints as well.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band

variable {ε : ℝ} {φ : ℝ → ℝ}

theorem Bump.strip_ae (h : Bump ε φ) {P : ℝ → Prop} :
    (∀ᵐ u ∂density φ, P u) ↔ ∀ᵐ u ∂volume.restrict (I ε), P u := by
  have hm : Measurable (fun u => ENNReal.ofReal (φ u ^ 2)) :=
    (h.smooth.continuous.pow 2).measurable.ennreal_ofReal
  have he (u : ℝ) : φ u ≠ 0 ↔ u ∈ Ioo (1-ε) (1+ε) := by
    rw [h.active,abs_lt,mem_Ioo]
    constructor
    · intro h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    intro h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [density,ae_withDensity_iff hm,I,← restrict_Ioo_eq_restrict_Icc,
    ae_restrict_iff' measurableSet_Ioo]
  simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,sq_pos_iff,he]

theorem Bump.eqOn_of_ae (h : Bump ε φ) (hε : 0 < ε) {E : Type*}
    [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ContinuousOn f (I ε)) (hg : ContinuousOn g (I ε))
    (he : f =ᵐ[density φ] g) : EqOn f g (I ε) :=
  Measure.eqOn_Icc_of_ae_eq volume (by linarith : 1-ε ≠ 1+ε) (h.strip_ae.mp he) hf hg

theorem Bump.le_on_of_ae (h : Bump ε φ) (hε : 0 < ε) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (I ε)) (hg : ContinuousOn g (I ε))
    (he : ∀ᵐ u ∂density φ, f u ≤ g u) : ∀ u ∈ I ε, f u ≤ g u := by
  have hm : ContinuousOn (fun u => max (f u) (g u)) (I ε) := by fun_prop
  have ha := h.eqOn_of_ae hε hm hg (he.mono fun _ hu => max_eq_right hu)
  exact fun u hu => (le_max_left _ _).trans (ha hu).le

theorem Bump.Icc_of_ae (h : Bump ε φ) (hε : 0 < ε) {l r : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (I ε)) (ha : ∀ᵐ u ∂density φ, f u ∈ Icc l r) :
    ∀ u ∈ I ε, f u ∈ Icc l r := by
  have hl := h.le_on_of_ae hε (continuousOn_const (c := l)) hf (ha.mono fun _ hu => hu.1)
  have hr := h.le_on_of_ae hε hf (continuousOn_const (c := r)) (ha.mono fun _ hu => hu.2)
  exact fun u hu => ⟨hl u hu,hr u hu⟩

end GsqgSingular.Band
