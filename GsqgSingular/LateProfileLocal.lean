/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfilePlane

@[expose] public section

/-!
# No wraparound in the nonlinear graph equation

A compactly supported kernel only uses a horizontal window of radius
|λ|d in the phase coordinate. On the overlap both the circle and the
background equations hold for a single copy, forcing the circle error
to vanish there. No prior support hypothesis on that error is needed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates

variable {I : Set ℝ} {e t d l ν β P r H : ℝ} {Z b : Event → ℝ}
  {p lam : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {Ψ Ψ₀ Ψb R : Field}

def Range (K : ℝ → ℝ → ℝ) (d : ℝ) : Prop := ∀ s, d < |s| → ∀ y, K s y = 0

theorem cutoff_range {ρ : ℝ → ℝ} (hs : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hd : 0 < d) (α c : ℝ) : Range (GraphKernel.cutoff ρ d α c) d := by
  intro s h y
  have hv : 1 ≤ |s/d| := by
    rw [abs_div,abs_of_pos hd,le_div_iff₀ hd,one_mul]
    exact h.le
  rw [GraphKernel.cutoff,hs _ hv,zero_mul,zero_mul]

theorem primitive_zero (hk : Range K d) {s : ℝ} (h : d < |s|) (v : ℝ) :
    GraphKernel.primitive K s v = 0 := by
  simp [GraphKernel.primitive,hk _ h]

theorem potential_local (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    {f g : Field} {x y : ℝ} (hy : y ∈ bands e)
    (hfg : ∀ s, |s-x| ≤ |l| * d → ∀ u ∈ bands e, f (s,u) = g (s,u)) :
    graphPotential K l p f (x,y) = graphPotential K l p g (x,y) := by
  have hxy := hfg x (by rw [sub_self,abs_zero]; positivity) y hy
  unfold graphPotential
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun s => ?_))
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hs : d < |s|
  · simp only [primitive_zero hk hs]
  by_cases hu : u ∈ bands e
  · have hx : |(x-l*s)-x| ≤ |l| * d := by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
      exact mul_le_mul_of_nonneg_left (not_lt.mp hs) (abs_nonneg _)
    simp only [separation,hxy,hfg _ hx u hu]
  · simp only [hp u hu,zero_mul]

/-- The exterior field only needs to agree at points of the graph.
This allows any representative away from the transition bands. -/
theorem bracket_local (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0) {f g : Field}
    {x y : ℝ} (hy : y ∈ bands e)
    (hfg : ∀ s, |s-x| ≤ |l| * d → ∀ u ∈ bands e, f (s,u) = g (s,u))
    (hΨ : Ψ (x/l,y+g (x,y)) = Ψ₀ (x/l,y+g (x,y))) :
    bracket K p l ν β f Ψ y x = bracket K p l ν β g Ψ₀ y x := by
  rw [bracket,bracket,potential_local hk hd hp hy hfg,
    hfg x (by rw [sub_self,abs_zero]; positivity) y hy,hΨ]

/-- Interior window and exterior window for one-sided phase transport. -/
def AgreeInner (e t l P : ℝ) (Z : Event → ℝ) (Ψ Ψ₀ : Field) : Prop :=
  ∀ x, |x| < P → ∀ y ∈ bands e,
    Ψ (x/l,y+Z ((t,x),y)) = Ψ₀ (x/l,y+Z ((t,x),y))

def AgreeOuter (e t l r : ℝ) (b : Event → ℝ) (Ψ Ψb : Field) : Prop :=
  ∀ x, r < |x| → ∀ y ∈ bands e,
    Ψ (x/l,y+b ((t,x),y)) = Ψb (x/l,y+b ((t,x),y))

/-- Only the open central cell enters the comparison. In particular,
any smooth extension of the primitive error off this cell gives the
same physical error. -/
def InteriorEquation (P : ℝ) (I : Set ℝ) (e : ℝ) (K : ℝ → ℝ → ℝ)
    (p lam : ℝ → ℝ) (Z : Event → ℝ) (t ν β : ℝ) (Ψ R : Field) : Prop :=
  ∀ x, |x| < P → ∀ y ∈ bands e, HasDerivWithinAt (fun s => Z ((s,x),y))
    (lam t * deriv (bracket K p (lam t) ν β (slice Z t) Ψ y) x + R (x,y)) I t

theorem of_global (P : ℝ) (h : ResidualEquation I e K p lam Z t ν β Ψ R) :
    InteriorEquation P I e K p lam Z t ν β Ψ R := fun x _ => h x

theorem inner (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    (hΨ : AgreeInner e t (lam t) P Z Ψ Ψ₀)
    (hZ : InteriorEquation P I e K p lam Z t ν β Ψ₀ R)
    {x y : ℝ} (hx : |x| + |lam t| * d < P) (hy : y ∈ bands e) :
    HasDerivWithinAt (fun s => copy P Z b ((s,x),y))
      (lam t * deriv (bracket K p (lam t) ν β (slice (copy P Z b) t) Ψ y) x
        + R (x,y)) I t := by
  have hr : 0 ≤ |lam t| * d := by positivity
  have he : bracket K p (lam t) ν β (slice (copy P Z b) t) Ψ y =ᶠ[𝓝 x]
      bracket K p (lam t) ν β (slice Z t) Ψ₀ y := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |x| < P - |lam t| * d by linarith))] with s hs
    refine bracket_local hk hd hp hy ?_ (hΨ s (by linarith) y hy)
    intro w hw u _
    have hw' : |w| ≤ P := by
      have h := abs_add_le (w-s) s
      rw [sub_add_cancel] at h
      linarith
    exact center hw' _ _ _ _
  rw [he.deriv_eq]
  exact (hZ x (by linarith) y hy).congr_of_eventuallyEq (Eventually.of_forall fun s =>
    center (show |x| ≤ P by linarith) _ _ _ _) (center (show |x| ≤ P by linarith) _ _ _ _)

theorem outer (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    (hΨ : AgreeOuter e t (lam t) r b Ψ Ψb)
    (hb : GraphEquation I e K p lam b t ν β Ψb)
    (ho : Overlap e I r P Z b) (ht : t ∈ I)
    {x y : ℝ} (hx : r + |lam t| * d < |x|) (hy : y ∈ bands e) :
    HasDerivWithinAt (fun s => copy P Z b ((s,x),y))
      (lam t * deriv (bracket K p (lam t) ν β (slice (copy P Z b) t) Ψ y) x) I t := by
  have hr : 0 ≤ |lam t| * d := by positivity
  have he : bracket K p (lam t) ν β (slice (copy P Z b) t) Ψ y =ᶠ[𝓝 x]
      bracket K p (lam t) ν β (slice b t) Ψb y := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with s hs
    refine bracket_local hk hd hp hy ?_ (hΨ s (by linarith) y hy)
    intro w hw u hu
    have hw' : r < |w| := by
      have h := abs_sub_abs_le_abs_sub s w
      rw [abs_sub_comm s w] at h
      linarith
    exact outside ho ht w hw' u hu
  rw [he.deriv_eq]
  refine (hb x y hy).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact outside ho hs x (by linarith) y hy

def singleError (H : ℝ) (R : Field) : Field := fun z => if |z.1| ≤ H then R z else 0

theorem residual (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    (h₀ : AgreeInner e t (lam t) P Z Ψ Ψ₀)
    (h₁ : AgreeOuter e t (lam t) r b Ψ Ψb)
    (hZ : InteriorEquation P I e K p lam Z t ν β Ψ₀ R)
    (hb : GraphEquation I e K p lam b t ν β Ψb)
    (ho : Overlap e I r P Z b) (ht : t ∈ I)
    (hin : H + |lam t| * d < P) (hout : r + |lam t| * d < H) :
    ResidualEquation I e K p lam (copy P Z b) t ν β Ψ (singleError H R) := by
  intro x y hy
  by_cases hx : |x| ≤ H
  · rw [singleError,ite_eq_left hx]
    exact inner hk hd hp h₀ hZ (by linarith) hy
  · rw [singleError,ite_eq_right hx,add_zero]
    exact outer hk hd hp h₁ hb ho ht (by linarith) hy

theorem zero_overlap (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    (h₀ : AgreeInner e t (lam t) P Z Ψ Ψ₀)
    (h₁ : AgreeOuter e t (lam t) r b Ψ Ψb)
    (hZ : InteriorEquation P I e K p lam Z t ν β Ψ₀ R)
    (hb : GraphEquation I e K p lam b t ν β Ψb)
    (ho : Overlap e I r P Z b) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    {x y : ℝ} (hin : |x| + |lam t| * d < P)
    (hout : r + |lam t| * d < |x|) (hy : y ∈ bands e) : R (x,y) = 0 := by
  have h := (inner (b := b) hk hd hp h₀ hZ hin hy).derivWithin (hi _ ht)
  rw [(outer hk hd hp h₁ hb ho ht hout hy).derivWithin (hi _ ht)] at h
  linarith only [h]

theorem error_bound (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    (h₀ : AgreeInner e t (lam t) P Z Ψ Ψ₀)
    (h₁ : AgreeOuter e t (lam t) r b Ψ Ψb)
    (hZ : InteriorEquation P I e K p lam Z t ν β Ψ₀ R)
    (hb : GraphEquation I e K p lam b t ν β Ψb)
    (ho : Overlap e I r P Z b) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hin : H + |lam t| * d < P) (hout : r + |lam t| * d < H)
    {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hR : Bounded (domain e) m B (fun z => R (lam t*z.1,z.2))) :
    Bounded (domain e) m B (fun z => singleError H R (lam t*z.1,z.2)) := by
  have hc : Continuous (fun z : Point => |lam t*z.1|) := (continuous_const.mul continuous_fst).abs
  apply local_bound
  intro z _
  have he := hc.continuousWithinAt (x := z) (s := domain e)
  rcases lt_or_ge |lam t*z.1| H with hx | hx
  · refine ⟨_,hR,?_⟩
    filter_upwards [he.eventually (gt_mem_nhds hx)] with w hw
    exact ite_eq_left (le_of_lt hw)
  · refine ⟨0,bounded_zero hB,?_⟩
    filter_upwards [self_mem_nhdsWithin,he.eventually
      (lt_mem_nhds (hout.trans_le hx))] with w hw hw'
    by_cases hs : |lam t*w.1| ≤ H
    · have h := zero_overlap hk hd hp h₀ h₁ hZ hb ho hi ht
        (show |lam t*w.1| + |lam t| * d < P by linarith) hw' hw.2
      exact (ite_eq_left hs).trans h
    · exact ite_eq_right hs

end GsqgSingular.LateProfile.Plane
