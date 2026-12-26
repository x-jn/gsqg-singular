/- Jianuo Xu, 2026. CC BY 4.0. Uses graph levels from
   x-jn/gsqg-blowup, Gsqg/LevelGraph.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.WaveClockGraph
public import GsqgSingular.GraphLevelTransport

@[expose] public section

/-!
# The graph equation in the two clocks

The potential and the true imposed shear are divided by ν in strip
time. Multiplication by ν recovers the physical bracket exactly. The
Lipschitz comparison shear is absent from this identity.
-/

noncomputable section
namespace GsqgSingular.TimeChange

open Set GsqgSingular.GraphLevel
open scoped ContDiff

theorem bracket_scale {ν : ℝ} (hν : 0 < ν) (K : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (L β : ℝ) (F Ψ : Field) (y : ℝ) :
    bracket K p L ν β F Ψ y =
      fun x => ν * bracket K p L 1 (β / ν) F (fun z => Ψ z / ν) y x := by
  funext x
  unfold bracket
  field_simp

namespace Change

variable {a T e t M β f : ℝ} {v p lam g χ : ℝ → ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ} {Ψ : Field} (h : Change a T v)
include h

theorem horizontal_bound (hat : a < T) (A : Admissible e (span a T v) p Z)
    (ht : t ∈ Icc a T) (hM : HorizontalBound (span a T v) e Z (clock T v t) M) :
    HorizontalBound (Icc a T) e (physicalGraph T v Z) t M := by
  intro x y hy
  have hw : ((t,x),y) ∈ shape (Icc a T) (bands e) := ⟨⟨ht,trivial⟩,hy⟩
  rw [h.spatial_graph hat A hw]
  exact hM x y hy

/-- Convert an equation expressed in strip time to the physical graph
identity, with both exterior terms restored. -/
theorem graph_equation (ht : t ∈ Icc a T)
    (hEq : GraphEquation (span a T v) e K p (lam ∘ physical a T v) Z (clock T v t)
      1 (β / v t) (fun z => Ψ z / v t)) :
    GraphEquation (Icc a T) e K p lam (physicalGraph T v Z) t (v t) β Ψ := by
  intro x y hy
  have hd := hEq x y hy
  simp only [Function.comp_apply,h.left ht] at hd
  rw [slice_physicalGraph,bracket_scale (h.pos t ht),deriv_const_mul_field]
  exact (h.push ht hd).congr_deriv (by rw [smul_eq_mul]; ring)

/-- The graph equations are equivalent, including at the two endpoints.
The inverse time has no role outside its verified range. -/
theorem graph_equation_iff (ht : t ∈ Icc a T) :
    GraphEquation (span a T v) e K p (lam ∘ physical a T v) Z (clock T v t)
      1 (β / v t) (fun z => Ψ z / v t) ↔
    GraphEquation (Icc a T) e K p lam (physicalGraph T v Z) t (v t) β Ψ := by
  refine ⟨h.graph_equation ht,?_⟩
  intro hEq x y hy
  have hp := h.pos _ ht
  have d := h.pull (F := fun r => physicalGraph T v Z ((r,x),y))
    (F' := lam t * deriv (bracket K p (lam t) (v t) β (slice (physicalGraph T v Z) t) Ψ y) x)
    (h.forward ht) (by rw [h.left ht]; exact hEq x y hy)
  rw [h.left ht,slice_physicalGraph,bracket_scale hp,deriv_const_mul_field] at d
  rw [Function.comp_apply,h.left ht]
  refine (d.congr_deriv ?_).congr_of_mem ?_ (h.forward ht)
  · field_simp
  · intro s hs
    simp only [Function.comp_apply,physicalGraph,eventClock,h.right hs]

/-- The explicit derivative formulation, for use when the graph
construction supplies the first derivative of its bracket directly. -/
theorem graph_equation_of_deriv (ht : t ∈ Icc a T)
    (hEq : ∀ x, ∀ y ∈ bands e, ∃ d : ℝ,
      HasDerivAt (bracket K p (lam t) 1 (β / v t) (slice Z (clock T v t))
        (fun z => Ψ z / v t) y) d x ∧
      HasDerivWithinAt (fun s => Z ((s,x),y)) (lam t * d) (span a T v) (clock T v t)) :
    GraphEquation (Icc a T) e K p lam (physicalGraph T v Z) t (v t) β Ψ := by
  apply h.graph_equation ht
  intro x y hy
  obtain ⟨d,hd,hZ⟩ := hEq x y hy
  rw [Function.comp_apply,h.left ht,hd.deriv]
  exact hZ

/-- Full return to physical time and the physical transport equation.
The stretch g, frequency and speed are evaluated on the same interval. -/
theorem graph_transport (hat : a < T) (hv : ContinuousOn v (Icc a T))
    (hf : 0 < f) (hg : ∀ r ∈ Icc a T, 0 < g r) (hχ : ContinuousOn χ (Icc a T))
    (hd : ∀ r ∈ Icc a T, HasDerivWithinAt g (χ r * g r) (Icc a T) r)
    (A : Admissible e (span a T v) p Z) (hn : Normalized e p) (hK : StripKernel K)
    (ht : t ∈ Icc a T) (hm : 0 ≤ M)
    (hM : HorizontalBound (span a T v) e Z (clock T v t) M)
    (hEq : GraphEquation (span a T v) e K p (freq f T g ∘ physical a T v) Z
      (clock T v t) 1 (β / v t) (fun z => Ψ z / v t))
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) :
    let w := W p (freq f T g) (physicalGraph T v Z)
    let u := GraphLevel.drift K (slice w t) (v t) (χ t) β z dΨ
    HasDerivWithinAt (fun r => slice w r z) (-(fderiv ℝ (slice w t) z u)) (Icc a T) t := by
  have hl := frequency_C1 (f := f) hat hg hχ hd
  have hl₀ := freq_pos hf (hg T (right_mem_Icc.mpr hat.le)) (hg t ht)
  exact (h.admissible_graph hat hv A).transport (uniqueDiffOn_Icc hat) hl hn hK ht hl₀.ne'
    (freq_derivative f T (hg t ht) (hd t ht)) hm (h.horizontal_bound hat A ht hM)
    (h.graph_equation ht hEq) z dΨ hΨ

end Change

open GsqgSingular.MovingFrame

/-- Apply the equation conversion to the frame and the speed that
occur in `st_t`. The advecting velocity contains the true shear, even
when the comparison shear is only Lipschitz. -/
theorem Late.frame_transport {a T α H C l Q S f A t e N : ℝ}
    {M : ℝ → Mat} {F : Frame T M} {p b : ℝ → ℝ} {Z : Event → ℝ}
    {K : ℝ → ℝ → ℝ} {Ψ : Field}
    (h : Late a T α C l Q S f F.g b (transverse F) (speed α H T F.g) A)
    (ha : a ∈ Ico 0 T) (hM : ContinuousOn M (Icc 0 T))
    (hZ : Admissible e (span a T (speed α H T F.g)) p Z)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ Icc a T) (hN : 0 ≤ N)
    (hb : HorizontalBound (span a T (speed α H T F.g)) e Z
      (clock T (speed α H T F.g) t) N)
    (hEq : GraphEquation (span a T (speed α H T F.g)) e K p
      (freq f T F.g ∘ physical a T (speed α H T F.g)) Z
      (clock T (speed α H T F.g) t) 1 (transverse F t / speed α H T F.g t)
      (fun z => Ψ z / speed α H T F.g t))
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) :
    let v := speed α H T F.g
    let w := W p (freq f T F.g) (physicalGraph T v Z)
    let u := GraphLevel.drift K (slice w t) (v t) (longitudinal F t) (transverse F t) z dΨ
    HasDerivWithinAt (fun r => slice w r z) (-(fderiv ℝ (slice w t) z u)) (Icc a T) t := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have hg (r) (hr : r ∈ Icc a T) := F.positive r (hsub hr)
  have hg' (r) (hr : r ∈ Icc a T) :
      HasDerivWithinAt F.g (longitudinal F r * F.g r) (Icc a T) r :=
    (F.dg r (hsub hr)).mono hsub
  have he : ContinuousOn F.e (Icc a T) := fun r hr =>
    ((F.de r (hsub hr)).mono hsub).continuousWithinAt
  have hMe := (hM.mono hsub).clm_apply he
  have hχ : ContinuousOn (longitudinal F) (Icc a T) :=
    (he.fst.mul hMe.fst).add (he.snd.mul hMe.snd)
  have hgc : ContinuousOn F.g (Icc a T) :=
    fun r hr => (hg' r hr).continuousWithinAt
  have hR := hg T (right_mem_Icc.mpr ha.2.le)
  have hv : ContinuousOn (speed α H T F.g) (Icc a T) :=
    continuousOn_const.mul ((hgc.div_const _).rpow_const
      (fun r hr => Or.inl (div_pos (hg r hr) hR).ne'))
  have hf : 0 < f := by
    rw [← h.coefficients.final]
    exact (h.coefficients.pos _ h.rescale.zero_mem).1
  exact h.rescale.graph_transport ha.2 hv hf hg hχ hg' hZ hn hK ht hN hb hEq z dΨ hΨ

end GsqgSingular.TimeChange
