/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphWindow
public import GsqgSingular.LateProfileTime

@[expose] public section

/-!
# The phase derivative of the prescribed graph

At fixed phase, the time derivative is the inhomogeneity plus the
physical horizontal derivative of the nonlinear bracket. This costs one
order of the rescaled bracket, independently of the observation time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal EarlyEnergy GraphLevel

variable {T ε H l B R lo hi t r : ℝ} {m a n : ℕ}
    {p : Tuning} {P : Profile p.α ε m}

namespace Clock
open Horizontal Horizontal.Capped Horizontal.VerticalJet
variable {I : Set ℝ} {C : Clock T} {G : Grid}
    {u F : C.Paths G (domain ε) m}
    {U : C.Paths G (domain ε) m → C.Paths G (domain ε) m}

theorem bounds_sum {s : Set Point} (hu : UniqueDiffOn ℝ s)
    {f g : Field} {D : ℝ}
    (hf : Estimates.Bounded s n B f) (hg : Estimates.Bounded s n D g) :
    Estimates.Bounded s n (B+D) (f+g) := by
  refine ⟨hf.reg.add hg.reg,fun k hk z hz => ?_⟩
  rw [iteratedFDerivWithin_add_apply ((hf.truncate hk).reg z hz)
    ((hg.truncate hk).reg z hz) hu hz]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound k hk z hz) (hg.bound k hk z hz))


def horizontal (ε : ℝ) (f : Field) : Field :=
  fun z => fderivWithin ℝ f (Estimates.domain ε) z (1,0)

theorem bounds_horizontal (he : 0 < ε) {f : Field}
    (hf : Estimates.Bounded (Estimates.domain ε) (n+1) B f) :
    Estimates.Bounded (Estimates.domain ε) n B (horizontal ε f) := by
  have hu : UniqueDiffOn ℝ (Estimates.domain ε) := uniqueDiffOn_univ.prod (unique_bands he)
  have hd := hf.reg.fderivWithin hu (m := n) (by simp)
  refine ⟨hd.clm_apply contDiffOn_const,fun k hk z hz => ?_⟩
  have h := norm_iteratedFDerivWithin_clm_apply_const
    (c := ((1,0) : Point)) (hd z hz) hu hz (by exact_mod_cast hk : (k : ℕ∞ω) ≤ n)
  rw [norm_iteratedFDerivWithin_fderivWithin hu hz,show ‖((1,0) : Point)‖ = 1 by
    simp [Prod.norm_def],one_mul] at h
  exact h.trans (hf.bound _ (Nat.succ_le_succ hk) _ hz)

theorem scaled_dx (u : C.Paths G (domain ε) m) (t : Time T) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun v => Estimates.rescale (graphPath u) t (C.scale t) (v,y))
      (C.sampleJet (dx u) 0 ((t,C.scale t*x),y)) x := by
  rw [sample_zero]
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (eval_dx u t x y)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change plane u (C.clip t) (C.scale t*v,y) = _
  rw [clip_val]
  exact plane_mem u t _ y.property


theorem horizontal_eq (u : C.Paths G (domain ε) m) (t : Time T)
    (hd : ContDiffOn ℝ 1 (Estimates.rescale (graphPath u) t (C.scale t))
      (Estimates.domain ε))
    {z : Point} (hz : z ∈ Estimates.domain ε) :
    horizontal ε (Estimates.rescale (graphPath u) t (C.scale t)) z =
      C.sampleJet (dx u) 0 ((t,C.scale t*z.1),z.2) := by
  have hs := hd.differentiableOn one_ne_zero _ hz
  have hx := hs.hasFDerivWithinAt.comp_hasDerivAt (t := Estimates.domain ε) z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
    (Eventually.of_forall fun _ => ⟨trivial,hz.2⟩)
  have hy : z.2 ∈ domain ε := (Horizontal.bands_eq_domain ε) ▸
    (show z.2 ∈ bands ε from hz.2)
  exact hx.unique (scaled_dx u t z.1 ⟨z.2,hy⟩)

theorem Solves.dot_eq (h : Solves F U r u)
    (hc : ContDiffOn ℝ 1 (graphPath u) (shape I (bands ε)))
    (hu : UniqueDiffOn ℝ I) (hs : I ⊆ Icc 0 T)
    (t : Time T) (ht : t.val ∈ I)
    (hd : ContDiffOn ℝ 1 (Estimates.rescale (graphPath (U u)) t (C.scale t))
      (Estimates.domain ε)) :
    EqOn (LateProfile.graphDot ε I (graphPath u) t (C.scale t))
      (Estimates.rescale (graphPath F) t (C.scale t) +
        horizontal ε (Estimates.rescale (graphPath (U u)) t (C.scale t)))
      (Estimates.domain ε) := by
  intro z hz

  have hy : z.2 ∈ domain ε := (Horizontal.bands_eq_domain ε) ▸
    (show z.2 ∈ bands ε from hz.2)
  let x := C.scale t*z.1
  have hd' := (hc.differentiableOn one_ne_zero ((t,x),z.2)
    ⟨⟨ht,trivial⟩,hz.2⟩).hasFDerivWithinAt
  have ht' := hd'.comp_hasDerivWithinAt (s := I) (t := shape I (bands ε)) t.val
    ((((hasDerivAt_id' t.val).prodMk (hasDerivAt_const t.val x)).prodMk
      (hasDerivAt_const t.val z.2)).hasDerivWithinAt)
    (fun _ h' => ⟨⟨h',trivial⟩,hz.2⟩)
  have ht₀ := (h.graph_time t x ⟨z.2,hy⟩).mono hs
  rw [Pi.add_apply,horizontal_eq (U u) t hd hz]
  exact (ht'.derivWithin (hu _ ht)).symm.trans (ht₀.derivWithin (hu _ ht))

theorem Solves.dot_bound (h : Solves F U r u)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hn : n+1 ≤ m) (hR : C.Reserve 0 m)
    (hc : ContDiffOn ℝ 1 (graphPath u) (shape I (bands ε)))
    (hu : UniqueDiffOn ℝ I) (hs : I ⊆ Icc 0 T)
    (t : Time T) (ht : t.val ∈ I) :
    Estimates.Bounded (Estimates.domain ε) n (2^m * ‖F‖ + 2^m * ‖U u‖)
      (LateProfile.graphDot ε I (graphPath u) t (C.scale t)) := by

  have h₀ := (rescaled he he' hR F t).truncate (Nat.le_of_succ_le hn)
  have h₁ := (rescaled he he' hR (U u) t).truncate hn
  have h₂ := bounds_horizontal he h₁
  exact (bounds_sum (uniqueDiffOn_univ.prod (unique_bands he)) h₀ h₂).congr
    (h.dot_eq hc hu hs t ht (h₁.reg.of_le (by simp)))

end Clock

namespace Prepared
variable (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
    (hX : ContinuousOn X (Icc 0 d.T))

theorem window_dot (hs : d.S < d.T) (hR : 0 ≤ R) (ha : m ≤ a) (hn : n+1 ≤ m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc d.S d.T,
      Estimates.Bounded (Estimates.domain ε) n D
        (LateProfile.graphDot ε (Icc d.S d.T) (h.sheet d ht hX) t (d.lam t)) := by
  let S := frame d ht h.frequency
  have hu := (h.budget S d.frequency.1 d.frequency.2 (path hX)).solves
  have hr := h.moment_order S d.frequency.1 hR ha
  have hi : Icc d.S d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left d.time.1
  have he := hu.dot_bound P.positive P.small hn hr (h.window_admissible d ht hX hs).smooth
    (uniqueDiffOn_Icc hs) hi
  refine ⟨_,?_,fun t h' => he ⟨t,hi h'⟩ h'⟩
  positivity

end Prepared
end GsqgSingular.SlowGraph
