/- Jianuo Xu. CC BY 4.0. This file is external to the library. -/
module

public import Solution

public section

open GsqgSingular Filter Set MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Acceptance

def twoModes : Field := fun x => Real.cos x.1 + Real.cos (x.1 + x.2)

theorem nonempty : Datum twoModes :=
  (speed_gain (α := 3/2) (by norm_num) (by norm_num)).1

/-- A positive period of genuine unforced smooth transport with strict kinetic gain. -/
theorem actual :
    ∃ (θ : Path) (u : Velocity) (t : ℝ),
      Solves (3/2) twoModes t θ u ∧ FiniteEnergy θ u t ∧
      mean (θ t) = 0 ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map twoModes (volume.restrict cell) ∧
      mean (fun x => (u 0 x).1 ^ 2 + (u 0 x).2 ^ 2) <
        mean (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) := by
  have ha : (1:ℝ) < 3/2 := by norm_num
  have hu : (3/2:ℝ) < 2 := by norm_num
  obtain ⟨_,θ,u,c,ε,hm,_,hε,ht,_,hg⟩ := speed_gain ha hu
  obtain ⟨t,h₁,h₂⟩ := exists_between hε
  have hlt := (ENNReal.ofReal_le_ofReal h₂.le).trans_lt ht
  obtain ⟨ψ,v,E,hm',_,_,hv⟩ := smooth_dynamics ha hu.le nonempty
  have hs : Solves (3/2) twoModes t θ u := hm.solves t h₁ hlt
  obtain ⟨hθ,hu'⟩ := hm'.unique t θ u hs
  have he := hv t h₁.le hlt
  have hm₁ := right_mem_Icc.mpr h₁.le
  refine ⟨θ,u,t,hs,?_,?_,?_,hg t ⟨h₁,h₂⟩⟩
  · unfold FiniteEnergy
    rw [hθ hm₁,hu' hm₁]
    exact he.1
  · rw [hθ hm₁]
    exact he.2.1
  · rw [hθ hm₁]
    exact he.2.2.2.1

/-- The hypothesis explicitly includes a finite maximal time. -/
theorem peak {f : Field} {T : ℝ} (hf : Datum f)
    (ht : lifetime (3/2) f = ENNReal.ofReal T)
    {θ : Path} {u : Velocity} (hm : Maximal (3/2) f θ u) :
    ¬ ExistsThrough (3/2) f T ∧
    (∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, 79/100 < (T-t)*(wiener (3/2) (θ t)).toReal) ∧
    BlowupAt (3/2) 1 (T • f) := by
  obtain ⟨_,he,hb,hall⟩ := finite_cost (by norm_num) (by norm_num) hf ht
  exact ⟨he,(hall θ u hm).2.2.2.1 _ (by norm_num),by simpa using hb.rescale zero_lt_one⟩

example : ¬∃ f T, BlowupAt 2 T f := no_blowup_two

end Acceptance

#print axioms Acceptance.actual
#print axioms Acceptance.peak
#print axioms GsqgSingular.localTheory
#print axioms GsqgSingular.through_iff
#print axioms GsqgSingular.finite_iff
#print axioms GsqgSingular.smooth_dynamics
#print axioms GsqgSingular.speed_gain
#print axioms GsqgSingular.finite_cost
#print axioms GsqgSingular.BlowupAt.rescale
#print axioms GsqgSingular.prescribed_iff_main
#print axioms GsqgSingular.no_blowup_two
#print axioms GsqgSingular.SharpTrain.optimal
#print axioms GsqgSingular.SharpTrain.continuation_iff
