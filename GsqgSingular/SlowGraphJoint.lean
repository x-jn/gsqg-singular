/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphContinuity
public import GsqgSingular.SlowGraphBounds
public import GsqgSingular.LateProfileLip

@[expose] public section

/-!
# Spatial jets with varying slow input

The observation point can move with the physical frequency. The Fourier
series converges uniformly in all parameters, before taking the scalar
profile. The parameter space need not be compact.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {T r α ε H l A B R lo hi : ℝ} {G : Grid} {m n a : ℕ}
    {C : Z → Clock T} {u : ∀ z, (C z).Paths G (domain ε) m}

theorem Varies.field (hu : Varies u)
    (h : ∀ z, (C z).Reserve 1 m) (hs : ∀ z, ‖u z‖ ≤ r)
    {f : Y → Z} {x : Y → ℝ} {t : Y → Time T}
    (hf : Continuous f) (hx : Continuous x) (ht : Continuous t) :
    Continuous fun z => Clock.field (u (f z)) (x z) (t z) := by
  simp_rw [← Clock.field_sum]
  refine continuous_tsum ?_ (tail_summable G r) ?_
  · intro j
    have hp : Continuous (phase G j) := by unfold phase; fun_prop
    exact (hp.comp hx).smul (((hu j).comp hf).eval ht)
  · intro j z
    rw [wave,norm_smul,phase_norm,one_mul]
    exact (norm_le_A ((C (f z)).pos (t z)).le _ _).trans
      (moving_tail (h (f z)) (hs (f z)) j (t z))


theorem Varies.graph (hu : Varies u)
    (h : ∀ z, (C z).Reserve 1 m) (hs : ∀ z, ‖u z‖ ≤ r)
    {f : Y → Z} {x : Y → ℝ} {t : Y → Time T} {y : Y → GraphLevel.bands ε}
    (hf : Continuous f) (hx : Continuous x) (ht : Continuous t) (hy : Continuous y) :
    Continuous fun z => Clock.graphPath (u (f z)) ((t z,x z),(y z).val) := by
  have hb (z : Y) : (y z).val ∈ domain ε := by
    rw [← Horizontal.bands_eq_domain]
    exact (y z).property
  have hy' := (continuous_subtypeVal.comp hy).subtype_mk hb
  have hv := hu.field h hs hf hx ht
  have hc := ((component (domain ε) m 0).continuous.comp hv).eval hy'
  refine (Complex.continuous_re.comp hc).congr fun z => ?_
  simp only [Function.comp_apply,Clock.graphPath,Clock.clip_val,Clock.plane,value]
  exact congrArg Complex.re (Horizontal.Compactness.rep_of_mem _ (hb z)).symm

theorem density_bound (P : Profile α ε m) :
    ∃ D : ℝ, 0 < D ∧ ∀ y, |GraphLevel.signedDensity P.φ y| ≤ D := by
  have h := (GraphLevel.signedDensity_smooth P.bump).continuous
  have hk : IsCompact (GraphLevel.bands ε) := isCompact_Icc.union isCompact_Icc
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),fun y => ?_⟩
  by_cases hy : y ∈ GraphLevel.bands ε
  · exact (show |GraphLevel.signedDensity P.φ y| ≤ D by
      simpa only [Real.norm_eq_abs] using hD y hy).trans (le_max_right _ _)
  rw [GraphLevel.signedDensity_support P.bump y (fun hy' =>
    hy ((union_subset_union interior_subset interior_subset) hy')),abs_zero]
  exact zero_le_one.trans (le_max_left _ _)


theorem uncurry_continuous {X : Type*} [TopologicalSpace X] (f : X → Field) :
    Continuous (Function.uncurry f) ↔ Continuous fun z : X × Point => f z.1 z.2 :=
  Iff.rfl

private theorem joint_of_samples {p : ℝ → ℝ} {D : ℝ}
    (hD : 0 < D) (hb : ∀ y, |p y| ≤ D)
    (L : Z → ℝ → ℝ) (F : Z → GraphLevel.Event → ℝ)
    (h : ∀ z, GraphLevel.Admissible ε (Icc 0 T) p (F z))
    (hc : Continuous fun v : ((Z × Time T) × Point) × GraphLevel.bands ε =>
      F v.1.1.1 ((v.1.1.2,L v.1.1.1 v.1.1.2 * v.1.2.1),v.2.val)) :
    Continuous (Function.uncurry fun z : Z × Time T =>
      GraphLevel.scalarPath p (L z.1) (F z.1) z.2) := by
  refine (uncurry_continuous _).mpr ?_
  exact LateProfile.continuous (p := p) (U := fun _ : Z × Time T => Icc 0 T)
    (F := fun v => F v.1) (s := fun v => v.2.val) (L := fun v => L v.1)
    (fun v => h v.1) (fun v => v.2.property) hD hb hc

namespace Inputs
variable {P : Profile α ε m} {S : Z → Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
    (d : Inputs S X lo hi) (h : Prepared P A H B lo hi R a l)

def background (v : Z × Time T) := (S v.1).profile P A (d.response h v.1) v.2

theorem conclusion (z : Z) : (S z).conclusion P A R (a:ℝ) (X z) (d.response h z) :=
  h.conclusion (S z) (d.lower z) (d.upper z) (X z) le_rfl le_rfl

variable [FirstCountableTopology Z] (hR : 1 ≤ R) (hm : m ≤ a)
include hR hm

theorem joint_graph :
    Continuous fun v : ((Z × Time T) × Point) × GraphLevel.bands ε =>
      Clock.graphPath (d.response h v.1.1.1)
        ((v.1.1.2,(S v.1.1.1).frequency v.1.1.2 * v.1.2.1),v.2.val) :=
  (d.coefficients h hR hm).graph (d.reserve h hR hm) (d.small h)
    continuous_fst.fst.fst
    (((d.frequency.comp continuous_fst.fst.fst).eval continuous_fst.fst.snd).mul
      continuous_fst.snd.fst)
    continuous_fst.fst.snd continuous_snd

theorem joint_profile : Continuous (Function.uncurry (d.background h)) := by
  obtain ⟨D,hD,hb⟩ := density_bound P
  unfold background Strip.profile
  refine joint_of_samples (ε := ε) (T := T) hD hb
    (fun z => TimeChange.freq (S z).f T (S z).F.g)
    (fun z => Clock.graphPath (d.response h z)) ?_ (d.joint_graph h hR hm)
  intro v
  have hv := d.conclusion h v
  unfold Strip.conclusion at hv
  exact hv.admissible


theorem joint_jets (hn : n+1 ≤ m) : EarlyProfile.CJets n (d.background h) := by
  have hb (v : Z × Time T) := (S v.1).level_estimate (d.conclusion h v.1) hn
    (h.moment_order (S v.1) (d.lower v.1) (zero_le_one.trans hR) hm)
    h.toReady.derivative_bound v.2.property
  exact LateProfile.uniform_jets (d.joint_profile h hR hm) (fun v => (hb v).1)
    (P.levelBound_nonneg n) (fun v => (hb v).2)

end Inputs
end GsqgSingular.SlowGraph.Parameter
