/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelScale
public import GsqgSingular.GraphLevelPeriodTransport
public import GsqgSingular.Interaction
public import GsqgSingular.Endpoint
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# Actual solutions from a smooth periodic level graph

The horizontal period in the graph coordinate is λ L. The grid case
λ L = 2π N also permits a graph with the smaller period 2π. We construct
the velocity using the specified Fourier multiplier and prove its
agreement with the graph stream before deriving transport.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Real

variable {α L δ a e S : ℝ} {G w Ψ : Field} {p lam : ℝ → ℝ}
  {I : Set ℝ} {Z : Event → ℝ}

theorem physical_differential (a δ : ℝ) (w : Field) (x v : Point) :
    fderiv ℝ (physical a δ w) x v = a * (δ⁻¹ * fderiv ℝ w (δ⁻¹ • x) v) := by
  change fderiv ℝ (a • (fun y => w (δ⁻¹ • y))) x v = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul]
  rfl

/-- The area factor δ² becomes δ after taking one physical derivative. -/
theorem physical_velocity (ha : α ≤ 2) (hδ : 0 < δ) (hf : SmoothPeriodic (physical a δ w))
    (he : Synthesis.potential α (physical a δ w) = physical (δ^2) δ Ψ) (x : Point) :
    Synthesis.velocity α (physical a δ w) x =
      δ • hamiltonian (fderiv ℝ Ψ (δ⁻¹ • x)) := by
  rw [Synthesis.velocity_as_potential ha hf,he]
  ext <;> simp only [Synthesis.rotatedGradient,physical_differential,hamiltonian,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

/-- Restoring the physical length scale in the unforced equation. -/
theorem physical_transport {W : Path} {t : ℝ} (ha : α ≤ 2) (hδ : 0 < δ)
    (hf : SmoothPeriodic (physical a δ (W t)))
    (he : Synthesis.potential α (physical a δ (W t)) = physical (δ^2) δ Ψ)
    (htr : ∀ z, HasDerivWithinAt (fun r => W r z)
      (-(fderiv ℝ (W t) z (hamiltonian (fderiv ℝ Ψ z)))) I t) (x : Point) :
    HasDerivWithinAt (fun r => physical a δ (W r) x)
      (-(fderiv ℝ (physical a δ (W t)) x (Synthesis.velocity α (physical a δ (W t)) x))) I t := by
  rw [physical_velocity ha hδ hf he,physical_differential,map_smul,smul_eq_mul,
    inv_mul_cancel_left₀ hδ.ne',← mul_neg]
  exact (htr (δ⁻¹ • x)).const_mul a

/-- The physical, uncentered scalar path on the standard torus. -/
def torusPath (hL : 0 < L) (a δ : ℝ) (p lam : ℝ → ℝ) (Z : Event → ℝ) : Path :=
  fun t => physical a δ (periodize hL (scalarPath p lam Z t))

/-- Horizontal frequency quantization for a graph which is 2π-periodic. -/
theorem periodic_grid {l : ℝ} {N : ℕ} (h : l * L = 2 * π * N) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2*π)) : Function.Periodic f (l * L) := by
  rw [h,mul_comm,← nsmul_eq_mul]
  exact hf.nsmul N

/-- On a periodic graph the uniform horizontal bound follows from C¹.
Periodicity is used only at the fixed time under consideration. -/
theorem Admissible.periodic_horizontal_bound (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) {P : ℝ} (hp : P ≠ 0)
    (hper : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t,x),y)) P) :
    ∃ M, 0 ≤ M ∧ HorizontalBound I e Z t M := by
  have hP : 0 < |P| := abs_pos.mpr hp
  let s := ({t} ×ˢ periodInterval |P|) ×ˢ bands e
  have hc : IsCompact s :=
    (isCompact_singleton.prod isCompact_Icc).prod (isCompact_Icc.union isCompact_Icc)
  have hs : s ⊆ shape I (bands e) := fun _ h => ⟨⟨h.1.1.symm ▸ ht,trivial⟩,h.2⟩
  let F := fderivWithin ℝ Z (shape I (bands e))
  have hF : ContinuousOn F (shape I (bands e)) := A.smooth.continuousOn_fderivWithin
    ((hi.prod uniqueDiffOn_univ).prod (unique_bands A.positive)) le_rfl
  have hD : ContinuousOn (fun q => F q ((0,1),0)) s :=
    (hF.mono hs).clm_apply continuousOn_const
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hD
  refine ⟨max M 0,le_max_right _ _,fun x y hy => ?_⟩
  let f (u : ℝ) := Z ((t,u),y)
  have hd (u : ℝ) : deriv f u = F ((t,u),y) ((0,1),0) :=
    ((A.smooth.differentiableOn one_ne_zero _ ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt.comp_hasDerivAt
      (t := shape I (bands e)) u
      (((hasDerivAt_const u t).prodMk (hasDerivAt_id' u)).prodMk (hasDerivAt_const u y))
      (Eventually.of_forall (fun _ => ⟨⟨ht,trivial⟩,hy⟩))).deriv
  have hp' : Function.Periodic f |P| := by
    rcases le_total 0 P with h | h
    · rw [abs_of_nonneg h]
      exact hper y hy
    · rw [abs_of_nonpos h]
      exact (hper y hy).neg
  obtain ⟨n,hn⟩ := center_translates hP x
  have hf : (fun r => f (r - n • |P|)) = f := funext ((hp'.zsmul n).sub_eq)
  have he : deriv f x = deriv f (center hP x) := by
    rw [← hn,← deriv_comp_sub_const,hf]
  change ‖F ((t,x),y) ((0,1),0)‖ ≤ _
  rw [← hd,he,hd]
  exact (hM ((t,center hP x),y) ⟨⟨rfl,abs_le.mp (abs_center hP x)⟩,hy⟩).trans (le_max_left _ _)

theorem Admissible.path_smooth (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hp : ContDiff ℝ ∞ p) (hl : ContDiffOn ℝ ∞ lam I)
    (hz : ContDiffOn ℝ ∞ Z (shape I (bands e))) :
    ContDiffOn ℝ ∞ (Function.uncurry (scalarPath p lam Z)) (I ×ˢ (univ : Set Point)) := by
  have hw : ContDiffOn ℝ ∞ (W p lam Z) (cylinder I) := by
    refine contDiffOn_infty.mpr fun n => ?_
    exact (A.W_smooth hi n (hl.of_le (by simp)) hp (hz.of_le (by simp))).of_le
      (le_add_of_nonneg_right (by simp))
  exact hw.comp ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd)
    (fun _ h => ⟨⟨h.1,trivial⟩,trivial⟩)

theorem Admissible.torus_regular (A : Admissible e (Icc 0 S) p Z)
    (hS : 0 < S) (hn : Normalized e p)
    (hp : ContDiff ℝ ∞ p) (hl : ContDiffOn ℝ ∞ lam (Icc 0 S))
    (hz : ContDiffOn ℝ ∞ Z (shape (Icc 0 S) (bands e)))
    (hL : 0 < L) (hw : 5/2 < L) (hδ : 0 < δ) (hs : δ * L = 2*π)
    (hper : ∀ t ∈ Icc 0 S, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t,x),y)) (lam t*L))
    (a : ℝ) : UniformDecay.Regular S (torusPath hL a δ p lam Z) := by
  refine ⟨hS,?_,fun t ht => physical_periodic a hδ hs (A.periodize_horizontal hL (hper t ht))
    (periodize_vertical hL _)⟩
  have h0 : ∀ t ∈ Icc 0 S, ∀ z : Point, 5/4 ≤ |z.2| → scalarPath p lam Z t z = 0 :=
    fun _ ht z => (A.W_bounds ht z.1 z.2 hn.upper hn.mass).2.2
  have hc := periodize_joint hL hw h0 (A.path_smooth (uniqueDiffOn_Icc hS) hp hl hz)
  let Q (q : ℝ × Point) := (q.1,δ⁻¹ • q.2)
  have hq : ContDiff ℝ ∞ Q := contDiff_fst.prodMk (contDiff_snd.const_smul _)
  have hmap : MapsTo Q (Icc 0 S ×ˢ (univ : Set Point)) (Icc 0 S ×ˢ (univ : Set Point)) :=
    fun _ h => ⟨h.1,trivial⟩
  exact (hc.comp hq.contDiffOn hmap).const_smul a

/-- With amplitude a used in both the kernel and the scalar, the graph
coefficient is one. This includes a = δ^α. The hypotheses ask only for
a graph, its equation and the normalized Green kernel. -/
theorem Admissible.solves (A : Admissible e (Icc 0 S) p Z)
    (ha : α ≤ 2) (hG : TorusKernel α G) (hS : 0 < S) (hn : Normalized e p)
    (hp : ContDiff ℝ ∞ p) (hl : ContDiffOn ℝ ∞ lam (Icc 0 S))
    (hz : ContDiffOn ℝ ∞ Z (shape (Icc 0 S) (bands e)))
    (hL : 0 < L) (hw : 5/2 < L) (hδ : 0 < δ) (hs : δ * L = 2*π)
    (hper : ∀ t ∈ Icc 0 S, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t,x),y)) (lam t*L))
    (hfix : ∀ t ∈ Icc 0 S, lam t ≠ 0 ∧ HasDerivWithinAt lam 0 (Icc 0 S) t)
    (he : ∀ t ∈ Icc 0 S, GraphEquation (Icc 0 S) e (onPeriod L (scaledKernel a δ G))
      p lam Z t 1 0 (fun _ => 0)) :
    let θ := torusPath hL a δ p lam Z
    Solves α (θ 0) S θ (fun t => Synthesis.velocity α (θ t)) := by
  intro θ
  have hr := A.torus_regular hS hn hp hl hz hL hw hδ hs hper a
  refine ⟨hS,rfl,hr.smooth,Interaction.velocity_smooth ha hr,hr.periodic,
    fun _ _ => Synthesis.velocity_periodic _ _,fun _ ht => Synthesis.velocity_law ha
      (hr.slice ht),?_⟩
  intro t ht
  let W (r : ℝ) := periodize hL (scalarPath p lam Z r)
  let K := scaledKernel a δ G
  let Ψ := cellPotential L K (W t)
  have hK := hG.scaled_strip L a hδ
  have hi := uniqueDiffOn_Icc hS
  obtain ⟨M,hm,hMt⟩ := A.periodic_horizontal_bound hi ht
    (mul_ne_zero (hfix t ht).1 hL.ne') (hper t ht)
  have hl₁ : ContDiffOn ℝ 1 lam (Icc 0 S) := hl.of_le (by simp)
  have h0 (q : Point) : 5/4 ≤ |q.2| → scalarPath p lam Z t q = 0 :=
    (A.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  have hc : Continuous (W t) :=
    (periodize_smooth hL hw h0 (slice_smooth (A.W_C1 hi hl₁) ht)).continuous
  have hpot : Synthesis.potential α (physical a δ (W t)) = physical (δ^2) δ Ψ := by
    funext x
    exact hG.physical_potential hδ hL hs (periodize_vertical hL _) hc (hr.slice ht) x
      (cellPotential_eq hL hw h0 _ (A.potential_integrable hi hl₁ hn hK ht _)).1
  refine physical_transport (W := W) ha hδ (hr.slice ht) hpot ?_
  intro z
  have h := A.period_transport hi hl₁ hn hK hL hw (hG.scaled_vertical a hs) ht
    (hfix t ht).1 (hfix t ht).2 hm hMt (he t ht) z
  simpa only [one_smul] using h

/-- Centering once at time zero preserves the full velocity and
transport law, and supplies a mean-zero datum. -/
theorem centered_solution {f : Field} {θ : Path} {u : Velocity}
    (h : Solves α f S θ u) :
    Datum (GsqgSingular.center f) ∧ Solves α (GsqgSingular.center f) S
      (fun t x => θ t x - mean f) u := by
  have hr : UniformDecay.Regular S θ := ⟨h.positive,h.smooth,h.periodic⟩
  have hf := hr.slice (left_mem_Icc.mpr h.positive.le)
  rw [h.initial] at hf
  exact ⟨centered_datum hf,Shift.solves_sub_const h _⟩

end GsqgSingular.GraphLevel
