module

public import GsqgSingular.PropagatorFrozen
public import GsqgSingular.PropagatorPath

@[expose] public section

/-! # Parameter dependence of the split right inverse

Both the generator and the chosen projection may vary. The estimates
need no commutation or spectral assumptions, so they also hold inside
each of the relative frequency sets of ev:cont.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} {F : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (P : E →L[ℝ] E)
    (hF : IntervalIntegrable F volume a b)
    {I : Type*} {l : Filter I} {F' : I → ℝ → E} {P' : I → E →L[ℝ] E}

include hF in
/-- L¹ convergence is stable under a converging family of operators. -/
theorem map_integral_tendsto (hab : a ≤ b)
    (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hP : Tendsto P' l (𝓝 P))
    (hf : Tendsto (fun i => ∫ r in a..b, ‖F r - F' i r‖) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in a..b, ‖P (F r) - P' i (F' i r)‖) l (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := P)).sub hP).norm.mul_const
    (∫ r in a..b, ‖F r‖)).add (hP.norm.mul hf)
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at h
  refine squeeze_zero (fun _ => intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
    (fun i => ?_) h
  have hi := hF.norm.const_mul ‖P - P' i‖
  have hj := (hF.sub (hF' i)).norm.const_mul ‖P' i‖
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on hab
    ((map_integrable P hF).sub (map_integrable (P' i) (hF' i))).norm
    (hi.add hj) (fun r _ => ?_)
  calc
    _ = ‖(P - P' i) (F r) + P' i (F r - F' i r)‖ := by
      change _ = ‖P (F r) - P' i (F r) + P' i (F r - F' i r)‖
      rw [map_sub,sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((P - P' i).le_opNorm _) ((P' i).le_opNorm _))

variable [CompleteSpace E]

/-- Continuity of the split right inverse for L¹ perturbations of the
source and generator, and operator norm perturbations of the splitting. -/
theorem frozen_tendstoUniformlyOn {A' : I → ℝ → E →L[ℝ] E} (hab : a ≤ b)
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hP : Tendsto P' l (𝓝 P))
    (ha : Tendsto (fun i => ∫ r in a..b, ‖A r - A' i r‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ r in a..b, ‖F r - F' i r‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun i => frozen (hA' i) (P' i) (hF' i))
      (frozen hA P hF) l (Icc a b) := by
  have h₁ := map_integral_tendsto (ContinuousLinearMap.id ℝ E - P) hF hab hF'
    ((tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E)).sub hP) hf
  have h₂ := map_integral_tendsto P hF hab hF' hP hf
  have hleft := solveInt_tendstoUniformlyOn hA hA' (hF.sub (map_integrable P hF))
    (fun i => (hF' i).sub (map_integrable (P' i) (hF' i)))
    (left_mem_Icc.mpr hab) (fun _ => left_mem_Icc.mpr hab) ha h₁
    (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := (0:E)))
  have hright := solveInt_tendstoUniformlyOn hA hA' (map_integrable P hF)
    (fun i => map_integrable (P' i) (hF' i))
    (right_mem_Icc.mpr hab) (fun _ => right_mem_Icc.mpr hab) ha h₂
    (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := (0:E)))
  exact hleft.add hright

/-- The relative data of one frequency in the first strip. -/
abbrev SplitData (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(Icc a b,E →L[ℝ] E) × Source a b E × (E →L[ℝ] E)

namespace SplitData

variable (hab : a ≤ b)

def base (p : SplitData a b E) : Data a b E := (p.1,p.2.1,⟨a,left_mem_Icc.mpr hab⟩,0)

def path (p : SplitData a b E) : C(Icc a b,E) :=
  ⟨_,(frozen_continuousOn (Data.generator_continuousOn (base hab p))
    p.2.2 (Data.source_integrable (base hab p)) hab).domRestrict⟩

theorem path_apply (p : SplitData a b E) (t : Icc a b) :
    path hab p t = frozen (Data.generator_continuousOn (base hab p)) p.2.2
      (Data.source_integrable (base hab p)) t := rfl

theorem continuous_path : Continuous (path hab : SplitData a b E → C(Icc a b,E)) := by
  have hc : Continuous (base hab : SplitData a b E → Data a b E) := by
    unfold base
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := frozen_tendstoUniformlyOn (Data.generator_continuousOn (base hab p))
    p.2.2 (Data.source_integrable (base hab p)) hab
    (fun q => Data.generator_continuousOn (base hab q))
    (fun q => Data.source_integrable (base hab q))
    ((continuous_snd.comp continuous_snd).tendsto p)
    (Data.generator_tendsto (hc.tendsto p)) (Data.source_tendsto (hc.tendsto p))
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h)

theorem stronglyMeasurable_path {Ω : Type*} [MeasurableSpace Ω] {p : Ω → SplitData a b E}
    (hp : StronglyMeasurable p) : StronglyMeasurable (fun w => path hab (p w)) :=
  (continuous_path hab).comp_stronglyMeasurable hp

end SplitData
end GsqgSingular.Propagator
