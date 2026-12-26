module

public import GsqgSingular.HyperplaneEnergy
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# Almost-everywhere derivative in `ev:mon`

Subtract the energy from the primitive of its upper derivative. The
resulting scalar function is monotone, hence differentiable almost
everywhere. This gives the classical differential statement without
assuming an operator derivative, even for a merely integrable forcing.
-/

noncomputable section
namespace GsqgSingular.Hyperplane.Evolution

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t b : ℝ} {S : Evolution E a t b} {X Y F : ℝ → E}

def workRate (S : Evolution E a t b) (F X : ℝ → E) (r : ℝ) :=
  -b * ‖X r‖ ^ 2 + 2 * ⟪S.H r (X r),F r⟫

def deficit (S : Evolution E a t b) (F X : ℝ → E) (r : ℝ) :=
  (∫ s in a..r, S.workRate F X s) - energy (S.H r) (X r)

theorem work_integrable (hat : a ≤ t) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) : IntervalIntegrable (S.workRate F X) volume a t := by
  have hH : ContinuousOn (fun r => S.H r (X r)) (uIcc a t) := by
    rw [uIcc_of_le hat]
    exact S.contH.clm_apply hX.continuous
  exact (((hX.continuous.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hat).const_mul (-b)).add
    ((inner_integrable hH hF).const_mul 2)

theorem deficit_monotone (hX : S.Orbit F X) (hF : IntervalIntegrable F volume a t) :
    MonotoneOn (S.deficit F X) (Icc a t) := by
  intro s hs u hu hsu
  have hi := work_integrable (hs.1.trans hs.2) hX hF
  have hsub := uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc hu)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs))) (hi.mono_set hsub)
  have he : energy (S.H u) (X u) - energy (S.H s) (X s) ≤ ∫ r in s..u, S.workRate F X r :=
    energy_integral hsu (hX.restrict hs.1 hu.2 hsu) (hF.mono_set hsub)
  unfold deficit
  linarith only [hadd,he]

theorem energy_derivative_ae (hat : a ≤ t) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) :
    ∀ᵐ r, r ∈ Icc a t → ∃ d : ℝ,
      HasDerivAt (fun u => energy (S.H u) (X u)) d r ∧ d ≤ S.workRate F X r := by
  have hm := deficit_monotone hX hF
  have hi := work_integrable hat hX hF
  filter_upwards [hm.ae_differentiableWithinAt_of_mem,hi.ae_hasDerivAt_integral,
    Measure.ae_ne volume a,Measure.ae_ne volume t] with r hd hg hra hrt hr
  have hn := Icc_mem_nhds (lt_of_le_of_ne hr.1 hra.symm) (lt_of_le_of_ne hr.2 hrt)
  have h₁ := hg (Icc_subset_uIcc hr) a left_mem_uIcc
  have h₂ := (hd hr).hasDerivWithinAt.hasDerivAt hn
  refine ⟨S.workRate F X r - derivWithin (S.deficit F X) (Icc a t) r,?_,
    sub_le_self _ hm.derivWithin_nonneg⟩
  have he : (fun u => energy (S.H u) (X u)) =
      (fun u => ∫ s in a..u, S.workRate F X s) - S.deficit F X := by
    funext u
    rw [Pi.sub_apply,deficit,sub_sub_cancel]
  rw [he]
  exact h₁.sub h₂

/-- Both derivative conclusions along the same homogeneous and driven
trajectories. The stronger integrated statements hold across all points. -/
theorem monotonicity_ae (hat : a ≤ t) (hY : S.Orbit 0 Y)
    (hX : S.Orbit F X) (hF : IntervalIntegrable F volume a t) :
    ∀ᵐ r, r ∈ Icc a t →
      HasDerivAt (fun u => bracket S.J (Y u) (X u)) (bracket S.J (Y r) (F r)) r ∧
      ∃ d : ℝ, HasDerivAt (fun u => energy (S.H u) (X u)) d r ∧
        d ≤ -b * ‖X r‖ ^ 2 + 2 * ⟪S.H r (X r),F r⟫ := by
  filter_upwards [energy_derivative_ae hat hX hF,hY.2,hX.2] with r he hy hx hr
  have hy' : HasDerivAt Y (S.A r (Y r)) r := by simpa only [Pi.zero_apply,add_zero] using hy hr
  exact ⟨bracket_deriv S.J (F := F) (k := S.κ r) (S.symm r hr) hy' (hx hr),he hr⟩

end GsqgSingular.Hyperplane.Evolution
