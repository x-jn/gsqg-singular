/- Jianuo Xu, 2026. CC BY 4.0. Extends the physical scaling argument
   in GsqgSingular/GraphLevelSolution.lean to the exterior potential. -/
module

public import GsqgSingular.WaveClockExternal
public import GsqgSingular.WaveClockPeriodic
public import GsqgSingular.GraphLevelSolution

@[expose] public section

/-!
# The first graph in torus coordinates

The statement here concerns a single component in an exterior field.
Both velocities are the prescribed Fourier multipliers on the 2π-torus.
There is no assertion that the exterior component is transported, or
that one such graph solves the full system by itself.
-/

noncomputable section
namespace GsqgSingular.FirstScale

open Set GsqgSingular.GraphLevel
open scoped Real ContDiff

variable {P α δ a T t f e : ℝ} {G θ Ψ : Field} {p : ℝ → ℝ}
  {Z : Event → ℝ}

theorem exterior_velocity (ha : α ≤ 2) (hδ : 0 < δ) (hθ : SmoothPeriodic θ)
    (x : Point) :
    Synthesis.velocity α θ x =
      δ • GraphLevel.hamiltonian (fderiv ℝ (exteriorStream α δ θ) (δ⁻¹ • x)) := by
  rw [Synthesis.velocity_as_potential ha hθ,exterior_physical α hδ θ]
  ext <;> simp only [Synthesis.rotatedGradient,physical_differential,
    GraphLevel.hamiltonian,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

theorem restore_with_exterior {w : Path} {I : Set ℝ} (ha : α ≤ 2)
    (hδ : 0 < δ) (hθ : SmoothPeriodic θ) (hw : SmoothPeriodic (physical a δ (w t)))
    (he : Synthesis.potential α (physical a δ (w t)) = physical (δ^2) δ Ψ)
    (htr : ∀ z, HasDerivWithinAt (fun r => w r z)
      (-(fderiv ℝ (w t) z (GraphLevel.hamiltonian (fderiv ℝ Ψ z) +
        GraphLevel.hamiltonian (fderiv ℝ (exteriorStream α δ θ) z)))) I t)
    (x : Point) :
    HasDerivWithinAt (fun r => physical a δ (w r) x)
      (-(fderiv ℝ (physical a δ (w t)) x (Synthesis.velocity α (physical a δ (w t)) x +
        Synthesis.velocity α θ x))) I t := by
  rw [physical_velocity ha hδ hw he, exterior_velocity ha hδ hθ, ← smul_add,
    physical_differential,map_smul,smul_eq_mul,inv_mul_cancel_left₀ hδ.ne',← mul_neg]
  exact (htr (δ⁻¹ • x)).const_mul a

theorem first_mem (ht : t ∈ Icc 0 T) : t-T ∈ Icc (-T) 0 :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem first_smooth (hZ : ContDiffOn ℝ ∞ Z (shape (Icc (-T) 0) (bands e))) :
    ContDiffOn ℝ ∞ (firstGraph T Z) (shape (Icc 0 T) (bands e)) := by
  let F (z : Event) : Event := ((z.1.1-T,z.1.2),z.2)
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_fst.fst.sub contDiff_const).prodMk contDiff_fst.snd).prodMk contDiff_snd
  exact hZ.comp hF.contDiffOn (fun _ h => ⟨⟨first_mem h.1.1,trivial⟩,h.2⟩)

/-- The original period is 2π in both coordinates. -/
def firstTorus (hP : 0 < P) (T f a δ : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) : Path :=
  fun t => physical a δ (firstPath hP T f p Z t)

theorem first_regular (hP : 0 < P) (hw : 5/2 < P)
    (hδ : 0 < δ) (hs : δ * P = 2*π) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (hp : ContDiff ℝ ∞ p) (hZ : ContDiffOn ℝ ∞ Z (shape (Icc (-T) 0) (bands e)))
    (hper : ∀ s ∈ Icc (-T) 0, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((s,x),y)) (f*P))
    (a : ℝ) :
    UniformDecay.Regular T (firstTorus hP T f a δ p Z) :=
  (first_admissible hT A).torus_regular hT hn hp (contDiffOn_const (c := f)) (first_smooth hZ)
    hP hw hδ hs (fun _ ht => hper _ (first_mem ht)) a

/-- The strip interacts with a prescribed smooth periodic scalar at
time t. The exterior velocity here is the Fourier multiplier of that
scalar. This statement also holds at both temporal endpoints. -/
theorem first_torus_transport (ha : α ≤ 2) (hG : TorusKernel α G)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (hf : 0 < f)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (hp : ContDiff ℝ ∞ p) (hZ : ContDiffOn ℝ ∞ Z (shape (Icc (-T) 0) (bands e)))
    (hper : ∀ s ∈ Icc (-T) 0, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((s,x),y)) (f*P))
    (ht : t ∈ Icc 0 T) (hθ : SmoothPeriodic θ)
    (he : GraphEquation (Icc (-T) 0) e (onPeriod P (scaledKernel a δ G)) p
      (fun _ => f) Z (t-T) 1 0 (exteriorStream α δ θ)) (x : Point) :
    let F := firstTorus hP T f a δ p Z
    HasDerivWithinAt (fun r => F r x)
      (-(fderiv ℝ (F t) x (Synthesis.velocity α (F t) x + Synthesis.velocity α θ x)))
      (Icc 0 T) t := by
  intro F
  let w := firstPath hP T f p Z
  let K := scaledKernel a δ G
  let stream := cellPotential P K (w t)
  have hr := first_regular hP hw hδ hs hT A hn hp hZ hper a
  have hi : UniqueDiffOn ℝ (Icc (-T) 0) := uniqueDiffOn_Icc (by linarith)
  obtain ⟨M,hm,hM⟩ := A.periodic_horizontal_bound hi (first_mem ht)
    (mul_ne_zero hf.ne' hP.ne') (hper _ (first_mem ht))
  have hK := hG.scaled_strip P a hδ
  have hc : Continuous (w t) := by
    have B := first_admissible hT A
    have hl : ContDiffOn ℝ 1 (fun _ => f) (Icc 0 T) := contDiffOn_const
    have h0 (q : Point) : 5/4 ≤ |q.2| → scalarPath p (fun _ => f) (firstGraph T Z) t q = 0 :=
      (B.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
    exact (periodize_smooth hP hw h0 (slice_smooth (B.W_C1 (uniqueDiffOn_Icc hT) hl) ht)).continuous
  have hpot : Synthesis.potential α (physical a δ (w t)) = physical (δ^2) δ stream := by
    funext z
    exact hG.physical_potential hδ hP hs (periodize_vertical hP _) hc (hr.slice ht) z
      ((first_stream hP hw hT A hn hK ht hm hM f).1 _)
  refine restore_with_exterior (w := w) ha hδ hθ (hr.slice ht) hpot ?_ x
  intro z
  rw [vertical_differential hP (exterior_vertical ha hθ hs) z]
  exact first_transport hP hw hT A hn hK (hG.scaled_vertical a hs) ht hf hm hM he z _
    (fun _ _ => ((exterior_smooth ha hθ δ).differentiable (by simp) _).hasFDerivAt)

end GsqgSingular.FirstScale
