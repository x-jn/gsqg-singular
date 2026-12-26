/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphFamily
public import GsqgSingular.SlowGraphWindow
public import GsqgSingular.LateProfileFamily

@[expose] public section

/-!
# Sampling the slow sheet at a moving time

Observation time may be the joining time or any continuous function
of the parameters and the normalized late clock.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ContDiff
namespace GsqgSingular.SlowGraph.Prepared
open Causal EarlyEnergy

variable {Z Y : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] [TopologicalSpace Y]
    {T U ε H l B R lo hi : ℝ} {m a : ℕ}
    {p : Tuning} {P : Profile p.α ε m} {X : Z → ℝ → PreparedOld.Input p.α B l}
    (h : Prepared P p.C H B lo hi R a l) (f : Family p H lo hi l T U Z)
    (ht : 0 < T) (hX : Continuous fun z : Z × Time T => X z.1 z.2)
    (hR : 1 ≤ R) (hm : m ≤ a)

omit [FirstCountableTopology Z] in
private theorem samples_of_joint (L : Z → ℝ → ℝ) (F : Z → GraphLevel.Event → ℝ)
    (hc : Continuous fun v : ((Z × Time T) × Point) × GraphLevel.bands ε =>
      F v.1.1.1 ((v.1.1.2,L v.1.1.1 v.1.1.2 * v.1.2.1),v.2.val))
    {g : Y → Z} {s : Y → ℝ} (hg : Continuous g)
    (hs : Continuous s) (hi : ∀ y, s y ∈ Icc 0 T) :
    LateProfile.Plane.Samples ε (fun y => L (g y)) s (fun y => F (g y)) := by
  let k : Y → Z × Time T := fun y => (g y,⟨s y,hi y⟩)
  have hk : Continuous k := hg.prodMk (hs.subtype_mk hi)
  exact hc.comp (((hk.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd)

include hR hm

theorem samples {g : Y → Z} {s : Y → ℝ} (hg : Continuous g)
    (hs : Continuous s) (hi : ∀ y, s y ∈ Icc 0 T) :
    LateProfile.Plane.Samples ε (fun y => (f.frame (g y)).lam) s
      (fun y => h.sheet (f.frame (g y)) ht (continuous_slice hX (g y))) := by
  exact samples_of_joint (ε := ε) (T := T) (fun z => (f.frame z).lam)
    (fun z => h.sheet (f.frame z) ht (continuous_slice hX z))
    ((h.family_inputs f ht hX).joint_graph h hR hm) hg hs hi


theorem samples_at_join :
    LateProfile.Plane.Samples ε (fun z => (f.frame z).lam) f.S
      (fun z => h.sheet (f.frame z) ht (continuous_slice hX z)) :=
  h.samples f ht hX hR hm (g := id) (s := f.S) continuous_id f.duration f.endTime

theorem samples_on_window :
    LateProfile.Plane.Samples ε
      (fun z : Z × Icc (0:ℝ) 1 => (f.frame z.1).lam)
      (fun z => f.S z.1 + (T-f.S z.1) * z.2)
      (fun z => h.sheet (f.frame z.1) ht (continuous_slice hX z.1)) := by
  refine h.samples f ht hX hR hm (g := Prod.fst)
    (s := fun z : Z × Icc (0:ℝ) 1 => f.S z.1 + (T-f.S z.1) * z.2) continuous_fst
    ((f.duration.comp continuous_fst).add
      ((continuous_const.sub (f.duration.comp continuous_fst)).mul continuous_snd.subtypeVal)) ?_
  intro z
  have hp := sub_nonneg.mpr (f.endTime z.1).2
  refine ⟨add_nonneg (f.endTime z.1).1 (mul_nonneg hp z.2.property.1),?_⟩
  exact (add_le_add le_rfl (mul_le_of_le_one_right hp z.2.property.2)).trans_eq
    (by ring)

end GsqgSingular.SlowGraph.Prepared
