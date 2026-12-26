/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPeriodPotential

@[expose] public section

/-!
# Transport and regularity across the periodic seam
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {L e t M ν : ℝ} {K : ℝ → ℝ → ℝ} {p lam : ℝ → ℝ}
  {I : Set ℝ} {Z : Event → ℝ}

theorem periodize_joint (hL : 0 < L) (hwide : 5/2 < L) {w : Path} {m : ℕ∞ω}
    (hw : ∀ t ∈ I, ∀ z : Point, 5/4 ≤ |z.2| → w t z = 0)
    (hs : ContDiffOn ℝ m (Function.uncurry w) (I ×ˢ (univ : Set Point))) :
    ContDiffOn ℝ m (Function.uncurry (fun t => periodize hL (w t))) (I ×ˢ (univ : Set Point)) := by
  rintro ⟨t,z⟩ ht
  obtain ⟨n,hn⟩ := center_translates hL z.2
  let Q (u : ℝ × Point) := (u.1,u.2 - (0,n • L))
  have hq : ContDiffOn ℝ m Q (I ×ˢ (univ : Set Point)) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const)
  have hc := (hs.comp hq (fun _ h => ⟨h.1,trivial⟩)) (t,z) ht
  apply hc.congr_of_eventuallyEq_of_mem _ ht
  have hf : Continuous (fun u : ℝ × Point => |u.2.2 - n • L|) :=
    (continuous_snd.snd.sub continuous_const).abs
  have ha : |z.2 - n • L| < L - 5/4 := by rw [hn]; linarith [abs_center hL z.2]
  filter_upwards [eventually_mem_nhdsWithin,
    hf.continuousWithinAt.eventually (gt_mem_nhds ha)] with u hu hh
  exact periodize_shift hL hwide (hw u.1 hu.1) n hh

/-- The graph equation with its one-period potential implies scalar
transport everywhere, including the seam. Horizontal periodicity of the
graph independently supplies the other period through periodize_horizontal. -/
theorem Admissible.period_transport (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) (hn : Normalized e p)
    (hK : StripKernel (onPeriod L K)) (hL : 0 < L) (hwide : 5/2 < L)
    (hp : ∀ r, Function.Periodic (K r) L)
    (ht : t ∈ I) (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam 0 I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (he : GraphEquation I e (onPeriod L K) p lam Z t ν 0 (fun _ => 0)) (z : Point) :
    let w : Path := fun r => periodize hL (scalarPath p lam Z r)
    let stream := cellPotential L K (w t)
    HasDerivWithinAt (fun r => w r z)
      (-(fderiv ℝ (w t) z (ν • hamiltonian (fderiv ℝ stream z)))) I t := by
  intro w stream
  have hs (q : Point) : 5/4 ≤ |q.2| → scalarPath p lam Z t q = 0 :=
    (A.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  have heq : stream = potential (onPeriod L K) (scalarPath p lam Z t) :=
    funext fun q => (cellPotential_eq hL hwide hs q
      (A.potential_integrable hi hl hn hK ht q)).2
  have heq' : fderiv ℝ stream z = fderiv ℝ (potential (onPeriod L K)
      (scalarPath p lam Z t)) (wrap hL z) :=
    (vertical_differential hL (cellPotential_vertical L (w t) hp) z).trans
      (congrArg (fun f => fderiv ℝ f (wrap hL z)) heq)
  have hd : fderiv ℝ (w t) z = fderiv ℝ (scalarPath p lam Z t) (wrap hL z) :=
    periodize_derivative hL hwide hs z
  rw [heq',hd]
  have hd' : HasDerivWithinAt lam (-2*0*lam t) I t := by simpa using hl'
  have ht' := A.transport hi hl hn hK ht hl0 hd' hm hM he (wrap hL z)
    0 (fun _ _ => hasFDerivAt_const _ _)
  simpa [w,scalarPath,periodize,drift,velocity,hamiltonian] using! ht'

end GsqgSingular.GraphLevel
