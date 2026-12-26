/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WaveClockTorus
public import GsqgSingular.GraphLevelTransfer
public import GsqgSingular.GlobalEnergyMargin
public import GsqgSingular.TorusFlow

@[expose] public section

/-!
# Recombining the first strip and the exterior scalar

The graph uses the concrete periodization of the Riesz kernel. Its
exterior stream is the area integral over the period cell. No forcing
remains in the total equation when the exterior scalar is constant on
the trajectories of the total velocity. Constructing the graph and the
self-consistent exterior data are separate existence problems.
-/

noncomputable section
namespace GsqgSingular.FirstScale

open Set MeasureTheory GsqgSingular.GraphLevel
open scoped Real ContDiff

variable {P α δ T f e : ℝ} {φ : ℝ → ℝ} {Z : Event → ℝ} {θ F : Path}

/-- The convolution in the coordinates used by the periodic graph. -/
def cellExterior (α δ P : ℝ) (g : Field) : Field :=
  fun z => (δ^α)⁻¹ * cellPotential P (periodicKernel α δ) (fun q => g (δ • q)) z

theorem cellExterior_eq (ha : 1 < α) (hb : α < 2) (hP : 0 < P)
    (hδ : 0 < δ) (hs : δ * P = 2*π) {g : Field} (hg : SmoothPeriodic g) :
    (∀ z, IntegrableOn (cellIntegrand (periodicKernel α δ) (fun q => g (δ • q)) z)
      (periodCell P)) ∧ cellExterior α δ P g = exteriorStream α δ g := by
  have h := exterior_cell (torus_kernel ha hb) hP hδ hs hg (a := δ^α) (by positivity)
  exact ⟨fun z => (h z).1,funext fun z => (h z).2.symm⟩

/-- If F is a transported component and θ is constant on the
characteristics, their sum is an unforced solution. -/
theorem sum_of_passive (hb : α ≤ 2) (hr : UniformDecay.Regular T F)
    (hθ : UniformDecay.Regular T θ)
    (hF : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F r x)
      (-(fderiv ℝ (F t) x (Synthesis.velocity α (F t + θ t) x))) (Icc 0 T) t)
    (hp : ∀ X, TorusFlow.Trajectory T (fun t => Synthesis.velocity α (F t + θ t)) X →
      ∀ t ∈ Icc 0 T, θ t (X t) = θ 0 (X 0)) :
    let g := F + θ
    let u := fun t => Synthesis.velocity α (g t)
    Solves α (g 0) T g u := by
  intro g u
  have h : UniformDecay.Regular T g :=
    ⟨hr.positive,hr.smooth.add hθ.smooth,
      fun _ ht => (GlobalEnergy.add_reg (hr.slice ht) (hθ.slice ht)).2⟩
  have hv := Interaction.velocity_smooth hb h
  have hu : TorusFlow.Regular T u :=
    TorusFlow.of_smooth h.positive hv (fun _ _ => Synthesis.velocity_periodic _ _)
  refine ⟨h.positive,rfl,h.smooth,hv,h.periodic,fun _ _ => Synthesis.velocity_periodic _ _,
    fun _ ht => Synthesis.velocity_law hb (h.slice ht),?_⟩
  intro t ht x
  obtain ⟨X,rfl,hX⟩ := TorusFlow.exists_trajectory hu ht x
  have hpass := TorusFlow.transport_of_constant hθ ht hX (hp X hX)
  have hsum := (hF t ht (X t)).add hpass
  have hder : fderiv ℝ (g t) (X t) = fderiv ℝ (F t) (X t) + fderiv ℝ (θ t) (X t) :=
    fderiv_add ((hr.slice ht).1.differentiable (by simp) _)
      ((hθ.slice ht).1.differentiable (by simp) _)
  rw [hder]
  rw [← neg_add] at hsum
  exact hsum

/-- The matching condition is necessary as well as sufficient. -/
theorem sum_iff_passive (hb : α ≤ 2) (hr : UniformDecay.Regular T F)
    (hθ : UniformDecay.Regular T θ)
    (hF : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F r x)
      (-(fderiv ℝ (F t) x (Synthesis.velocity α (F t + θ t) x))) (Icc 0 T) t) :
    let g := F + θ
    let u := fun t => Synthesis.velocity α (g t)
    Solves α (g 0) T g u ↔
      ∀ X, TorusFlow.Trajectory T u X → ∀ t ∈ Icc 0 T, θ t (X t) = θ 0 (X 0) := by
  intro g u
  refine ⟨?_,sum_of_passive hb hr hθ hF⟩
  intro hsol X hX t ht
  have hF' : F t (X t) = F 0 (X 0) := by
    have he := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => F r (X r)) (f' := fun _ => (0 : ℝ)) (C := 0)
      (fun _ hm => TorusFlow.passive_along hr.positive hr.smooth hF hX hm)
      (by simp) (left_mem_Icc.mpr hr.positive.le) ht
    simpa [sub_eq_zero] using he
  have hg := TorusFlow.transported hsol hX ht
  change F t (X t) + θ t (X t) = F 0 (X 0) + θ 0 (X 0) at hg
  rw [hF'] at hg
  exact add_left_cancel hg

/-- Actual first strip, including horizontal quantization and the
exterior potential evaluated at the physical time s+T. The expression
for the recovered scalar uses the same graph at the physical time t.
The last equivalence isolates characteristic matching exactly. -/
theorem first_interaction {N : ℕ} (ha : 1 < α) (hb : α < 2) (h : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hT : 0 < T)
    (hZ : ContDiffOn ℝ ∞ Z (shape (Icc (-T) 0) (bands e)))
    (hsmall : ∀ q ∈ shape (Icc (-T) 0) (bands e), |Z q| +
      ‖fderivWithin ℝ Z (shape (Icc (-T) 0) (bands e)) q ((0,0),1)‖ ≤ 1/16)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hf : 0 < f) (hN : f * P = 2*π*N)
    (hper : ∀ s ∈ Icc (-T) 0, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((s,x),y)) (2*π*N))
    (hθ : UniformDecay.Regular T θ)
    (heq : ∀ s ∈ Icc (-T) 0, GraphEquation (Icc (-T) 0) e (onPeriod P (periodicKernel α δ))
      (signedDensity φ) (fun _ => f) Z s 1 0 (cellExterior α δ P (θ (s+T)))) :
    let F := firstTorus hP T f (δ^α) δ (signedDensity φ) Z
    let g := F + θ
    let u := fun t => Synthesis.velocity α (g t)
    UniformDecay.Regular T F ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F r x)
        (-(fderiv ℝ (F t) x (u t x))) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, ∀ X, ∀ y ∈ bands e,
        F t (δ • (X,y + Z ((t-T,f*X),y))) = δ^α * Band.b φ y) ∧
      ((∀ X, TorusFlow.Trajectory T u X → ∀ t ∈ Icc 0 T, θ t (X t) = θ 0 (X 0)) ↔
        Solves α (g 0) T g u ∧ Datum (GsqgSingular.center (g 0)) ∧
          Solves α (GsqgSingular.center (g 0)) T (fun t x => g t x - mean (g 0)) u) := by
  intro F g u
  have A := admissible_of_bump h he he' (hZ.of_le (by simp)) hsmall
  have hn := normalized h he'
  rw [← hN] at hper
  have hr : UniformDecay.Regular T F :=
    first_regular hP hw hδ hs hT A hn (signedDensity_smooth h) hZ hper (δ^α)
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) : HasDerivWithinAt (fun r => F r x)
      (-(fderiv ℝ (F t) x (Synthesis.velocity α (F t + θ t) x))) (Icc 0 T) t := by
    rw [GlobalEnergy.velocity_sum_two hb.le (hr.slice ht) (hθ.slice ht),Pi.add_apply]
    have hg := heq _ (first_mem ht)
    rw [sub_add_cancel,(cellExterior_eq ha hb hP hδ hs (hθ.slice ht)).2] at hg
    exact first_torus_transport (a := δ^α) hb.le (torus_kernel ha hb) hP hw hδ hs hT hf
      A hn (signedDensity_smooth h) hZ hper ht (hθ.slice ht) hg x
  refine ⟨hr,hF,?_,?_⟩
  · intro t ht X y hy
    exact ((first_admissible hT A).torus_graph (lam := fun _ => f) ha hb h
      (uniqueDiffOn_Icc hT) contDiffOn_const hP hw hδ hs ht (hr.slice ht) X hy).1
  · have hiff := sum_iff_passive hb.le hr hθ hF
    refine ⟨?_,fun hsol => hiff.mp hsol.1⟩
    intro hp
    have hsol := hiff.mpr hp
    exact ⟨hsol,centered_solution hsol⟩

end GsqgSingular.FirstScale
