/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowMaterial
public import GsqgSingular.FlowReflection
public import GsqgSingular.FlowTorus

@[expose] public section

/-!
# Passive profiles transported by the actual velocity

Over the open domain of smooth survival both the active datum and the
profile may vary. Every mixed derivative of the transported profile
depends continuously on these two inputs in the uniform topology of
the closed cylinder.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.TorusFlow
open SmoothStability

variable {α S : ℝ} {θ : Path} {u : Velocity}

/-- The passive profile along the velocity selected by the classical
initial value problem. -/
def profile (p : domain α S × Smooth) : Path :=
  passive (of_solves (solves p.1)) p.2.val

theorem profile_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (g : Smooth) :
    EqOn (profile (f,g)) (passive (of_solves h) g.val) (Icc 0 S) :=
  fun t ht => activePassive_eq hα hu f h g ⟨t,ht⟩

theorem profile_initial (p : domain α S × Smooth) : profile p 0 = p.2.val :=
  passive_initial _ _

theorem profile_regular (p : domain α S × Smooth) : UniformDecay.Regular S (profile p) :=
  passive_regular _ (solves p.1).velocitySmooth p.2.regular

theorem profile_transport (p : domain α S × Smooth) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => profile p r x)
      (-(fderiv ℝ (profile p t) x (velocity p.1 t x))) (Icc 0 S) t :=
  passive_transport _ (solves p.1).velocitySmooth p.2.regular ht x

theorem profile_mean_zero (p : domain α S × Smooth) (hg : mean p.2.val = 0)
    {t : ℝ} (ht : t ∈ Icc 0 S) : Datum (profile p t) :=
  FlowTorus.passive_datum (solves p.1) ⟨p.2.regular, hg⟩ ⟨t,ht⟩

theorem profile_even (hα : 1 < α) (hu : α ≤ 2) (p : domain α S × Smooth)
    (hf : ∀ x, p.1.val.val (-x) = p.1.val.val x)
    (hg : ∀ x, p.2.val (-x) = p.2.val x) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    profile p t (-x) = profile p t x :=
  FlowReflection.passive_even hα hu (solves p.1) hf hg ht x

private theorem mixed_first {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Path} (h : Mixed.Family S n F) :
    Mixed.Family S n (fun z : X × Y => F z.1) := by
  intro i hi
  obtain ⟨hr, g, hc, he⟩ := h i hi
  exact ⟨fun z => hr z.1, fun z => g (z.1.1,z.2),
    hc.comp (continuous_fst.fst.prodMk continuous_snd), fun z => he (z.1.1,z.2)⟩

theorem profile_family (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) :
    Mixed.Family S n (profile (α := α) (S := S)) := by
  have hb : Mixed.Slices S (profile (α := α) (S := S)) := by
    refine ⟨profile_regular, fun z => activePassive hα hu S z.1 z.2, ?_, fun _ => rfl⟩
    exact ((activePassive hα hu S).continuous.comp continuous_fst).eval continuous_snd
  induction n with
  | zero => exact Mixed.Family.zero hb
  | succ n ih =>
    have h := Mixed.scalar_family hα hu S n
    have hx := mixed_first (Y := Smooth) (h.horizontal hu)
    have hy := mixed_first (Y := Smooth) (h.vertical hu)
    refine Mixed.Family.succ hb (((hx.mul ih.spatial_x).add
      (hy.mul ih.spatial_y)).neg.congr ?_)
    intro p t ht
    funext x
    have he := (profile_transport p ht x).derivWithin (uniqueDiffOn_Icc (solves p.1).positive _ ht)
    rw [EnergyUnique.gradient_components] at he
    exact he.symm

/-- All one-sided time derivatives with values in the smooth spatial topology. -/
def profileTime (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) :
    C(domain α S × Smooth, C(Icc (0:ℝ) S, Smooth)) :=
  ContinuousMap.curry ⟨_, Mixed.continuous_state (profile_family hα hu S n)⟩

theorem profileTime_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (g : Smooth) (n : ℕ) (t : Icc 0 S) (x : Point) :
    (profileTime hα hu S n (f,g) t).val x =
      iteratedDerivWithin n (fun r => passive (of_solves h) g.val r x) (Icc 0 S) t := by
  refine (Mixed.time_eq S (profile (f,g)) n t x).trans (iteratedDerivWithin_congr ?_ t.property)
  exact fun _ hr => congrFun (profile_eq hα hu f h g hr) x

/-- Uniform topology over time and the full period cell for each mixed derivative. -/
def profileMixed (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (n : ℕ) (w : List Bool) :
    C(domain α S × Smooth, C(Icc (0:ℝ) S, C(cell, ℝ))) :=
  ContinuousMap.curry ⟨_, (continuous_jet w).comp
    (Mixed.continuous_state (profile_family hα hu S n))⟩

theorem profileMixed_apply (hα : 1 < α) (hu : α ≤ 2) (p : domain α S × Smooth)
    (n : ℕ) (w : List Bool) (t : Icc 0 S) :
    profileMixed hα hu S n w p t = jet w (profileTime hα hu S n p t) := rfl

/-- A pointwise series of initial profiles, after centering, reconstructs the
active scalar at all times via those same coefficients. -/
theorem profile_sum {ι : Type*} {a : ι → ℝ} {g : ι → Smooth} {c : ℝ}
    (hα : 1 < α) (hu : α ≤ 2) (f : domain α S) (h : Solves α f.val.val S θ u)
    (hs : ∀ y, HasSum (fun i => a i * (g i).val y) (f.val.val y + c))
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    HasSum (fun i => a i * profile (f,g i) t x) (θ t x + c) := by
  refine (transport_sum (q := fun i => (g i).val) h hs ht x).congr_fun ?_
  intro i
  rw [profile_eq hα hu f h (g i) ht]

end GsqgSingular.TorusFlow
