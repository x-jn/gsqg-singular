/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileResult
public import GsqgSingular.EarlyEnergyMixed

@[expose] public section

/-!
# From the integrated primitive to the graph equation

All time derivatives in this module are physical derivatives. In
particular if ds/dt = ν, the time derivative of the primitive is ν Uₛ.
Mixed derivatives are justified by integration, also at the endpoints.
No second time derivative is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Primitive
open GraphLevel GraphLevel.Estimates

variable {I : Set ℝ} {a c t x y e l ν β : ℝ} {K : ℝ → ℝ → ℝ}
  {b Z U D : Event → ℝ} {p lam : ℝ → ℝ} {Ψ Ψb : Field}

section Exchange

variable {u v : ℝ → ℝ → ℝ}

def Dx (v : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ := deriv (fun w => v w s) x

theorem increment (ht : t ∈ Icc a c)
    (hu : ∀ x, ∀ s ∈ Icc a c, HasDerivWithinAt (u x) (v x s) (Icc a c) s)
    (hux : ∀ s ∈ Icc a c, ∀ x, DifferentiableAt ℝ (fun z => u z s) x)
    (hvx : ∀ s ∈ Icc a c, ∀ x, DifferentiableAt ℝ (fun z => v z s) x)
    (hv : ContinuousOn v.uncurry (univ ×ˢ Icc a c))
    (hd : ContinuousOn (Dx v).uncurry (univ ×ˢ Icc a c)) (x : ℝ) :
    (∫ s in a..t, Dx v x s) = Dx u x t - Dx u x a := by
  have hs : Icc a t ⊆ Icc a c := Icc_subset_Icc_right ht.2
  have hsub : Icc (x-1) (x+1) ×ˢ Icc a t ⊆ (univ : Set ℝ) ×ˢ Icc a c :=
    fun _ h => ⟨trivial,hs h.2⟩
  have hh := EarlyEnergy.compact_deriv (F := v) (D := Dx v) isCompact_Icc
    (hv.mono hsub) (hd.mono hsub) (fun z _ s hs' => (hvx s (hs hs') z).hasDerivAt)
    (show x ∈ Ioo (x-1) (x+1) by constructor <;> linarith)
  have heq : (fun z => ∫ s in Icc a t, v z s) = fun z => u z t - u z a := by
    funext z
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s h => (hu z s (hs h)).continuousWithinAt.mono hs) ?_
      (((ContinuousOn.uncurry_left z (mem_univ _) hv).mono hs).intervalIntegrable_of_Icc ht.1)
    intro s h
    exact (hu z s (hs (Ioo_subset_Icc_self h))).hasDerivAt
      (Icc_mem_nhds h.1 (h.2.trans_le ht.2))
  rw [heq] at hh
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  exact hh.unique (((hux _ ht x).hasDerivAt).sub
    ((hux _ (hs (left_mem_Icc.mpr ht.1)) x).hasDerivAt))

theorem exchange (ht : t ∈ Icc a c)
    (hu : ∀ x, ∀ s ∈ Icc a c, HasDerivWithinAt (u x) (v x s) (Icc a c) s)
    (hux : ∀ s ∈ Icc a c, ∀ x, DifferentiableAt ℝ (fun z => u z s) x)
    (hvx : ∀ s ∈ Icc a c, ∀ x, DifferentiableAt ℝ (fun z => v z s) x)
    (hv : ContinuousOn v.uncurry (univ ×ˢ Icc a c))
    (hd : ContinuousOn (Dx v).uncurry (univ ×ˢ Icc a c)) (x : ℝ) :
    HasDerivWithinAt (Dx u x) (Dx v x t) (Icc a c) t := by
  let _ : Fact (t ∈ Icc a c) := ⟨ht⟩
  have hc := ContinuousOn.uncurry_left x (mem_univ _) hd
  have hi := (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable
    (μ := volume)
  have hh : HasDerivWithinAt (fun w => Dx u x a + ∫ s in a..w, Dx v x s)
      (Dx v x t) (Icc a c) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)).const_add _
  refine hh.congr_of_mem (fun w hw => ?_) ht
  rw [increment hw hu hux hvx hv hd x,add_sub_cancel]

end Exchange

def graph (b U : Event → ℝ) (w : Event) : ℝ :=
  b w + deriv (fun x => U ((w.1.1,x),w.2)) w.1.2

/-- Exact combined source, equal to A_d v + N(v) before taking a
horizontal derivative. No linear/nonlinear splitting is required here. -/
def source (K : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (l ν β : ℝ)
    (z b Ψ Ψb : Field) : Field := fun q =>
  ν⁻¹ * (bracket K p l ν β z Ψ q.2 q.1 - bracket K p l ν β b Ψb q.2 q.1)

def error (K : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (l ν β : ℝ)
    (z b Ψ Ψb D : Field) : Field :=
  source K p l ν β z b Ψ Ψb - (ν⁻¹ * l⁻¹) • D

theorem bracket_smooth (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) {M : ℝ} (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hΨ : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → DifferentiableAt ℝ Ψ z)
    (ν β : ℝ) (y : ℝ) (hy : y ∈ bands e) :
    Differentiable ℝ (bracket K p (lam t) ν β (slice Z t) Ψ y) := by
  rw [A.bracket_eq hi hl hn hK ht hl0 hy]
  intro x
  have hz := (A.smooth.differentiableOn one_ne_zero ((t,x),y)
    ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  have hq := (hz.comp_hasDerivAt (t := shape I (bands e)) x
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
    (Eventually.of_forall (fun _ => ⟨⟨ht,trivial⟩,hy⟩))).const_add y
  let z := (x/lam t,y+Z ((t,x),y))
  have hp := (A.potential_C1 hi hl hn hK ht hm hM).1.differentiable one_ne_zero z
  have hy' := A.height_bound hi ht hy x
  have hd := (hp.const_mul ν).add (hΨ z hy'.1 hy'.2)
  exact (hd.comp x (((hasDerivAt_id' x).div_const (lam t)).prodMk hq).differentiableAt).sub
    ((hq.pow 2).const_mul (β/2)).differentiableAt

theorem residual {a c : ℝ} (ht : t ∈ Icc a c)
    (hl : lam t ≠ 0) (hν : ν ≠ 0)
    (hb : GraphEquation (Icc a c) e K p lam b t ν β Ψb)
    (h₀ : ∀ y ∈ bands e, Differentiable ℝ
      (bracket K p (lam t) ν β (slice (graph b U) t) Ψ y))
    (h₁ : ∀ y ∈ bands e, Differentiable ℝ
      (bracket K p (lam t) ν β (slice b t) Ψb y))
    (hu : ∀ y ∈ bands e, ∀ x, ∀ s ∈ Icc a c,
      HasDerivWithinAt (fun q => U ((q,x),y)) (D ((s,x),y)) (Icc a c) s)
    (hux : ∀ y ∈ bands e, ∀ s ∈ Icc a c,
      Differentiable ℝ (fun x => U ((s,x),y)))
    (hdx : ∀ y ∈ bands e, ∀ s ∈ Icc a c,
      Differentiable ℝ (fun x => D ((s,x),y)))
    (hc : ∀ y ∈ bands e, ContinuousOn
      (fun z : ℝ × ℝ => D ((z.2,z.1),y)) (univ ×ˢ Icc a c))
    (hj : ∀ y ∈ bands e, ContinuousOn
      (fun z : ℝ × ℝ => deriv (fun x => D ((z.2,x),y)) z.1) (univ ×ˢ Icc a c)) :
    ResidualEquation (Icc a c) e K p lam (graph b U) t ν β Ψ
      (differentiated ν (lam t) (error K p (lam t) ν β
        (slice (graph b U) t) (slice b t) Ψ Ψb (slice D t))) := by
  intro x y hy
  let F := bracket K p (lam t) ν β (slice (graph b U) t) Ψ y
  let G := bracket K p (lam t) ν β (slice b t) Ψb y
  let d := fun z => D ((t,z),y)
  have he : deriv (fun z => error K p (lam t) ν β
        (slice (graph b U) t) (slice b t) Ψ Ψb (slice D t) (z,y)) x =
      ν⁻¹*(deriv F x - deriv G x) - ν⁻¹*(lam t)⁻¹ * deriv d x := by
    have hF := (h₀ y hy x).hasDerivAt
    have hG := (h₁ y hy x).hasDerivAt
    have hD := (hdx y hy t ht x).hasDerivAt
    exact (((hF.sub hG).const_mul ν⁻¹).sub
      (hD.const_mul (ν⁻¹*(lam t)⁻¹))).deriv
  have heq : lam t * deriv F x + differentiated ν (lam t)
      (error K p (lam t) ν β (slice (graph b U) t) (slice b t) Ψ Ψb (slice D t)) (x,y) =
      lam t * deriv G x + deriv d x := by
    rw [differentiated,he]
    field_simp
    ring
  rw [heq]
  exact (hb x y hy).add (exchange (u := fun z s => U ((s,z),y))
    (v := fun z s => D ((s,z),y)) ht (hu y hy) (hux y hy) (hdx y hy)
    (hc y hy) (hj y hy) x)

end GsqgSingular.LateProfile.Primitive
