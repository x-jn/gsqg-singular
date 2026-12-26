/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileExteriorSmooth
public import GsqgSingular.FirstProfileSmoothTime

@[expose] public section

/-!
# The physical transport and the smooth spatial jets of the time derivative

The cutoff exterior stream is part of the vector field in this
statement. On a nested prefix its transport agrees with the actual
uncut younger velocity. A time derivative of the exterior stream
is neither asserted nor used.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter Scales SmoothStability
open scoped ContDiff Topology

variable {X : Type*} [TopologicalSpace X] {α δ b f γ M : ℝ}
  {d : FrameChain.WaveBounds} {K : ℕ → ℝ} {a g : X → Path}

def constantField (c : ℝ) : Smooth :=
  ⟨fun _ => c,contDiff_const,fun _ _ => rfl⟩

def motion (hu : α ≤ 2) (δ : ℝ) (q ψ : Smooth) : Smooth × Smooth :=
  let u := SmoothStability.drift hu (Spatial.product (constantField (δ^α)) q)
  (Spatial.sum u.1 (Spatial.neg (dy ψ)), Spatial.sum u.2 (dx ψ))

def tendency (q : Smooth) (v : Smooth × Smooth) : Smooth :=
  Spatial.neg (Spatial.sum (Spatial.product v.1 (dx q)) (Spatial.product v.2 (dy q)))

theorem motion_eq (hu : α ≤ 2) (δ : ℝ) (q ψ : Smooth) (x : Point) :
    ((motion hu δ q ψ).1.val x,(motion hu δ q ψ).2.val x) =
      Synthesis.velocity α (δ^α • q.val) x + Synthesis.rotatedGradient ψ.val x := rfl

theorem tendency_eq (q : Smooth) (v : Smooth × Smooth) (x : Point) :
    (tendency q v).val x = -(fderiv ℝ q.val x (v.1.val x,v.2.val x)) := by
  rw [EnergyUnique.gradient_components]
  rfl

theorem continuous_motion (hu : α ≤ 2) (δ : ℝ) {q ψ : X → Smooth}
    (h : Continuous q) (hψ : Continuous ψ) :
    Continuous (fun z => motion hu δ (q z) (ψ z)) := by
  have hv := (continuous_drift hu).comp
    (Spatial.continuous_product (continuous_const (y := constantField (δ^α))) h)
  exact (Spatial.continuous_sum hv.fst (Spatial.continuous_neg (continuous_dy.comp hψ))).prodMk
    (Spatial.continuous_sum hv.snd (continuous_dx.comp hψ))

theorem continuous_tendency {q : X → Smooth} {v : X → Smooth × Smooth}
    (h : Continuous q) (hv : Continuous v) :
    Continuous (fun z => tendency (q z) (v z)) :=
  Spatial.continuous_neg (Spatial.continuous_sum
    (Spatial.continuous_product hv.fst (continuous_dx.comp h))
    (Spatial.continuous_product hv.snd (continuous_dy.comp h)))


def ClosedMotion (α b δ : ℝ) (a g : X → Path) : Prop :=
  ∃ (V : C(X × Icc (0:ℝ) (T b), Smooth × Smooth))
    (D : C(X × Icc (0:ℝ) (T b), Smooth)),
    ∀ z : X × Icc (0:ℝ) (T b), ∀ x : Point,
      ((V z).1.val x,(V z).2.val x) = Synthesis.velocity α (δ^α • g z.1 z.2) x +
        Synthesis.rotatedGradient (PeriodicYoung.stream α δ (a z.1 z.2)) x ∧
      (D z).val x = -(fderiv ℝ (g z.1 z.2) x ((V z).1.val x,(V z).2.val x)) ∧
      (D z).val x = UniformDecay.time (T b) (g z.1) z.2 x ∧
      HasDerivWithinAt (fun t => g z.1 t x) ((D z).val x) (Icc 0 (T b)) z.2

theorem closed_motion (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : TrialYoung.UniformL1 (T b) a)
    (H : ∀ i, State α b δ f γ M d K (a i) (g i))
    (hc : Continuous (fun z : X × Icc (0:ℝ) (T b) =>
      (⟨g z.1 z.2,(H z.1).regular z.2 z.2.property⟩ : Smooth))) :
    ClosedMotion α b δ a g := by
  let q : X × Icc (0:ℝ) (T b) → Smooth :=
    fun z => ⟨g z.1 z.2,(H z.1).regular z.2 z.2.property⟩
  let ψ := exteriorField ha hu hδ hd hi
  let v := fun z => motion hu.le δ (q z) (ψ z)
  have hv : Continuous v := continuous_motion hu.le δ hc
    (exterior_continuous ha hu hδ hd hi)
  refine ⟨⟨v,hv⟩,⟨fun z => tendency (q z) (v z),continuous_tendency hc hv⟩,?_⟩
  intro z x
  have he := motion_eq hu.le δ (q z) (ψ z) x
  have ht := tendency_eq (q z) (v z) x
  have h : HasDerivWithinAt (fun t => g z.1 t x) ((tendency (q z) (v z)).val x)
      (Icc 0 (T b)) z.2 := by
    rw [ht]
    unfold v
    rw [he]
    exact (H z.1).rough z.2 z.2.property x
  exact ⟨he,ht,(h.derivWithin (uniqueDiffOn_Icc (T_pos b) z.2 z.2.property)).symm,h⟩

end GsqgSingular.FirstProfile
