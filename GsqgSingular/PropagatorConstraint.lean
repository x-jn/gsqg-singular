module

public import GsqgSingular.PropagatorTrace

@[expose] public section

/-! # The selected path for strongly measurable families of data

The normal, terminal bracket, and both evaluation times vary with the
parameters. No separability of the space of bounded operators is used.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

/-- A generator, L¹ source, left endpoint, terminal vector, terminal
time and scalar bracket. -/
abbrev Constraint (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Data a b E × Icc a b × ℝ

namespace Constraint

variable {a b : ℝ} {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : E →L[ℝ] H) (R : E →L[ℝ] E) (J : H →L[ℝ] H)

def back (p : Constraint a b E) : E :=
  flow (Data.generator_continuousOn p.1) p.2.1 p.1.2.2.1 p.1.2.2.2

def forward (p : Constraint a b E) : E :=
  Data.path (p.1.1,p.1.2.1,p.1.2.2.1,(0:E)) p.2.1

def correction (p : Constraint a b E) : ℝ :=
  p.2.2 - ⟪J (ι p.1.2.2.2), ι (forward p)⟫

def path (p : Constraint a b E) : C(Icc a b,E) :=
  Data.truncated (p.1.2.2.1,p.1.1,p.1.2.1,p.1.2.2.1,
    (correction ι J p / ‖ι (back p)‖^2) • R (back p))

theorem path_apply (p : Constraint a b E) (u : Icc a b) :
    path ι R J p u = tracePath (Data.generator_continuousOn p.1) (Data.source_integrable p.1)
      ι R J p.1.2.2.1 p.2.1 p.1.2.2.2 p.2.2 u := rfl

theorem continuous_back : Continuous (back : Constraint a b E → E) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hu : Continuous (fun q : Constraint a b E => (q.2.1:ℝ)) := by fun_prop
  have hv : Continuous (fun q : Constraint a b E => (q.1.2.2.1:ℝ)) := by fun_prop
  have hy : Continuous (fun q : Constraint a b E => q.1.2.2.2) := by fun_prop
  have hd := Data.generator_tendsto (continuous_fst.tendsto p)
  change Tendsto back (𝓝 p) (𝓝 (back p))
  exact flow_apply_tendsto (I := Constraint a b E)
    (A' := fun q => Data.generator q.1) (s' := fun q => q.2.1)
    (t' := fun q => q.1.2.2.1) (y' := fun q => q.1.2.2.2)
    (Data.generator_continuousOn p.1) (fun q => Data.generator_continuousOn q.1)
    p.2.1.property (fun q => q.2.1.property) p.1.2.2.1.property (fun q => q.1.2.2.1.property)
    hd (hu.tendsto p) (hv.tendsto p) (hy.tendsto p)

theorem continuous_forward : Continuous (forward : Constraint a b E → E) := by
  have hc : Continuous (fun p : Constraint a b E =>
      (p.1.1,p.1.2.1,p.1.2.2.1,(0:E))) := by fun_prop
  exact (Data.continuous_path.comp hc).eval (continuous_fst.comp continuous_snd)

theorem continuous_correction :
    Continuous (correction ι J : Constraint a b E → ℝ) := by
  unfold correction
  exact (continuous_snd.comp continuous_snd).sub
    ((J.continuous.comp (ι.continuous.comp (by fun_prop))).inner (𝕜 := ℝ)
      (ι.continuous.comp continuous_forward))

/-- Only the limiting normal needs to be nonzero. -/
theorem continuousAt_path (p : Constraint a b E) (hne : ι (back p) ≠ 0) :
    ContinuousAt (path ι R J) p := by
  have hb : Continuous (back : Constraint a b E → E) := continuous_back
  have hden := (ι.continuous.comp hb).norm.pow 2
  have hrot := R.continuous.comp hb
  have h : ContinuousAt (fun q => (correction ι J q / ‖ι (back q)‖^2) • R (back q)) p :=
    ((continuous_correction ι J).continuousAt.div hden.continuousAt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).smul hrot.continuousAt
  have hp : ContinuousAt (id : Constraint a b E → Constraint a b E) p := continuousAt_id
  exact Data.continuous_truncated.continuousAt.comp
    (hp.fst.snd.snd.fst.prodMk (hp.fst.fst.prodMk
      (hp.fst.snd.fst.prodMk (hp.fst.snd.snd.fst.prodMk h))))

/-- Strong measurability of the formula. Its interpretation as a
prescribed terminal value when the terminal normal is nonzero is proved
in `tracePath_terminal`. -/
theorem stronglyMeasurable_path {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Constraint a b E}
    (hp : StronglyMeasurable p) : StronglyMeasurable (fun w => path ι R J (p w)) := by
  have hden := ((ι.continuous.comp continuous_back).norm.pow 2).comp_stronglyMeasurable hp
  have hrot := (R.continuous.comp continuous_back).comp_stronglyMeasurable hp
  have h := (((continuous_correction ι J).comp_stronglyMeasurable hp).div hden).smul hrot
  exact Data.stronglyMeasurable_truncated (hp.fst.snd.snd.fst.prodMk (hp.fst.fst.prodMk
    (hp.fst.snd.fst.prodMk (hp.fst.snd.snd.fst.prodMk h))))

end Constraint
end GsqgSingular.Propagator
